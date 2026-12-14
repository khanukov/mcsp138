import Median.Wire
import Median.Input
open Pnp3.ComplexityInterfaces
namespace Median.Executable
open Circuit Hash Oracle Input Wire Fixed Reduction
variable (n s : ℕ)

abbrev Box := Word → Bool
def call (q : Box) (r : Request n s) := q (write (emit r))
def feasible (q : Box) (st : State n s) := call n s q (.feasible st)
def chooseD (q : Box) (st : State n s) (_ : Unit) : Option Word × ℕ :=
  let L := size n s
  let a := Oracle.run (fun m => call n s q (.countBelow st m)) (bisect 1 (2^L+1) L)
  let b := Oracle.run (fun p => call n s q (.select st a.1 p)) (recover [] L)
  (some b.1,a.2+b.2)
def chooseR (q : Box) (st : State n s) (r : Coins n s) : Option Word × ℕ :=
  let L := size n s
  let a := Oracle.run (fun i => if h : i < L+2 then !(call n s q (.extend st r ⟨i,h⟩ []))
        else true) (bisect 0 (L+2) (L+1))
  let j : depth n s := ⟨a.1 % (L+2),Nat.mod_lt _ (by omega)⟩
  if call n s q (.collision st r j) then (none,a.2+1) else
    let b := Oracle.run (fun p => call n s q (.extend st r j p)) (recover [] L)
    (some b.1,a.2+1+b.2)

variable {I : Type}
def engine (member : State n s → Bool) (sel : State n s → I → Option Word × ℕ)
    (st : State n s) (xs : List Bool) : List I → Report n s
| [] => finish n s st xs (if member st then none else some none)
| r::rs =>
  if member st then
    let a := sel st r
    let b := match a.1 with
    | none => engine member sel st xs rs
    | some w =>
      let x := unpack n s w
      readUntil (table n s x) (some (some (some x),0)) none
        (fun j bit ys => engine member sel (some (x,j,bit)) ys rs)
        (startPos n s st) (2^n-startPos n s st) xs
    b.map (fun z => (z.1,1+a.2+z.2))
  else finish n s st xs (some none)

def deterministic (q : Box) (xs : Word) : Report n s :=
  engine n s (feasible n s q) (chooseD n s q) none xs (List.replicate (3*size n s+1) ())
def random (q : Box) (xs : Word) (rs : List (Coins n s)) : Report n s :=
  engine n s (feasible n s q) (chooseR n s q) none xs rs

noncomputable section
open scoped Classical
def box2 : Box := fun l => decide (L2 l)
def box3 : Box := fun l => decide (L3 l)

theorem call3 (r : Request n s) : call n s box3 r = decide (Reduction.answer r) := by
  simp [call,box3,direct3]
theorem call2 (r : Request n s) (h : (emit r).c = 0) :
    call n s box2 r = decide (Reduction.answer r) := by
  simp [call,box2,direct2 r h]

theorem chooseDSpec : chooseD n s box3 = det n s := by
  funext st i
  simp only [chooseD,call3,Reduction.answer,det,rebuildD]
theorem chooseRSpec : chooseR n s box2 = rebuildR n s := by
  funext st r
  have a (j p) : call n s box2 (.extend st r j p) = decide (Q2prefix n s st r j p) :=
    call2 n s _ rfl
  have b (j) : call n s box2 (.collision st r j) = decide (Q2pair n s st r j) :=
    call2 n s _ rfl
  simp only [chooseR,a,b,rebuildR,emptyQuery,decide_eq_true_eq]
  rfl

theorem engineEq (q : Box) (hq : ∀ st, feasible n s q st = true ↔ nonemptyQ n s st)
    (sel : State n s → I → Option Word × ℕ) (st : State n s) (xs : Word) (rs : List I) :
    engine n s (feasible n s q) sel st xs rs = online n s sel st xs rs := by
  induction rs generalizing st xs with
  | nil => simp only [engine,online,hq]
  | cons r rs ih =>
    rw [engine,online]
    simp only [hq,ih]
    split <;> cases (sel st r).1 <;> rfl

theorem detStream (xs : Word) :
    deterministic n s box3 xs =
      if xs.length = 2^n then some (machine n s (det n s) (fun j => xs.getD j false) none
        (List.replicate (3*size n s+1) ())) else none := by
  unfold deterministic
  rw [chooseDSpec,engineEq,streamSpec]
  intro st
  simp [feasible,call3,Reduction.answer]

theorem randStream (xs : Word) (rs : List (Coins n s)) :
    random n s box2 xs rs =
      if xs.length = 2^n then some (machine n s (rebuildR n s) (fun j => xs.getD j false) none rs)
      else none := by
  unfold random
  rw [chooseRSpec,engineEq,streamSpec]
  intro st
  rw [feasible,call2 _ _ _ rfl,decide_eq_true_eq]
  rfl
end
end Median.Executable
