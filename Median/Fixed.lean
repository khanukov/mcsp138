import Median.Matrix
open Pnp3.ComplexityInterfaces
namespace Median.Fixed
open Straight Matrix Ports Encoding Circuit Reduction
-- No external predicate or runtime evidence occurs in an emitted job.
structure Job where
  a : ℕ
  b : ℕ
  c : ℕ
  body : E

def inputs {a b c} (x : Bitstring a) (y : Bitstring b) (z : Bitstring c) : Inputs
  | 0 => fill x
  | 1 => fill y
  | 2 => fill z
  | _ => fun _ => false

def run (q : Job) (x : Bitstring q.a) (y : Bitstring q.b) (z : Bitstring q.c) :=
  test (inputs x y z) [] q.body
def yes (q : Job) := ∃ x, ∀ y, ∃ z, run q x y z = true

def two (a b : ℕ) (e : E) := Job.mk a b 0 e
theorem twoTruth (a b : ℕ) (e : E) :
    yes (two a b e) ↔ ∃ x : Bitstring a, ∀ y : Bitstring b,
      test (inputs x y (Fin.elim0 : Bitstring 0)) [] e = true := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,fun y => ?_⟩
    obtain ⟨z,hz⟩ := h y
    have eq : z = (Fin.elim0 : Bitstring 0) := funext fun i => Fin.elim0 i
    rw [eq] at hz
    exact hz
  rintro ⟨x,h⟩
  exact ⟨x,fun y => ⟨Fin.elim0,h y⟩⟩

theorem check2 {q : Form2} {e : E} (h : Spec2 q e) :
    yes (two q.a.width q.b.width e) ↔ holds2 q := by
  rw [twoTruth,binary2]
  refine exists_congr fun x => forall_congr' fun y => ?_
  exact h (inputs x y (Fin.elim0 : Bitstring 0)) (root _ x _ rfl) (root _ y _ rfl)
theorem check3 {q : Form3} {e : E} (h : Spec3 q e) :
    yes ⟨q.a.width,q.b.width,q.c.width,e⟩ ↔ holds3 q := by
  rw [yes,binary3]
  refine exists_congr fun x => forall_congr' fun y => exists_congr fun z => ?_
  exact h (inputs x y z) (root _ x _ rfl) (root _ y _ rfl) (root _ z _ rfl)

variable {n s : ℕ}
def emit : Request n s → Job
  | .feasible st => two (size n s) (n+1) (initTest n s st)
  | .extend st r j p => two (size n s) (n+1) (extTest n s st r j p)
  | .collision st r j => two (size n s + size n s) (n+1) (pairTest n s st r j)
  | .countBelow st m =>
    let L := size n s
    ⟨firstW L,challengeW L 0,replyW L (n+1),countTest n s st m⟩
  | .select st u p =>
    let L := size n s
    let a := firstW L
    let b := challengeW L n
    let c := replyW L (n+1)
    ⟨L+(a+a),n+1+(b+b),c+c,selectTest n s st u p⟩

theorem direct (r : Request n s) : yes (emit r) ↔ Reduction.answer r := by
  cases r with
  | feasible st => exact (check2 (initSpec n s st)).trans (Forms.existenceSpec n s st).symm
  | extend st k j p =>
    exact (check2 (extSpec n s st k j p)).trans (Forms.extensionSpec n s st k j p).symm
  | collision st k j =>
    exact (check2 (Matrix.pairSpec n s st k j)).trans (Forms.twoSpec n s st k j).symm
  | countBelow st m =>
    exact (check3 (countSpec n s st m)).trans (Forms.thresholdSpec n s st m).symm
  | select st u p =>
    exact (check3 (Matrix.selectSpec n s st u p)).trans (Forms.selectionSpec n s st u p).symm

theorem arity (r : Request n s) :
    (emit r).a+((emit r).b+(emit r).c) = wiresNeeded r := by cases r <;> rfl
end Median.Fixed
