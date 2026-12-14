import Median.Compiler
import Median.Forms

open Pnp3.ComplexityInterfaces
open Pnp3.Complexity.Uniform.V1 hiding Bitstring
namespace Median.Reduction
open Circuit Oracle Encoding Prenex Forms Compiler
noncomputable section

-- The actual oracle vocabulary of the compact streaming algorithm.
inductive Request (n s : ℕ) where
  | feasible (st : State n s)
  | extend (st : State n s) (r : Coins n s) (j : depth n s) (p : Word)
  | collision (st : State n s) (r : Coins n s) (j : depth n s)
  | countBelow (st : State n s) (m : ℕ)
  | select (st : State n s) (u : ℕ) (p : Word)

variable {n s m : ℕ}
def answer : Request n s → Prop
  | .feasible st => nonemptyQ n s st
  | .extend st r j p => Q2prefix n s st r j p
  | .collision st r j => Q2pair n s st r j
  | .countBelow st v => Q3size n s st v
  | .select st u p => Q3prefix n s st u p

abbrev Formula := Sum Form2 Form3
def formula : Request n s → Formula
  | .feasible st => .inl (existence n s st)
  | .extend st r j p => .inl (extension n s st r j p)
  | .collision st r j => .inl (two n s st r j)
  | .countBelow st v => .inr (threshold n s st v)
  | .select st u p => .inr (selection n s st u p)

def binary : Formula → Prop
  | .inl q => ∃ x, ∀ y, raw2 q x y
  | .inr q => ∃ x, ∀ y, ∃ z, raw3 q x y z

theorem exactBinary (r : Request n s) : answer r ↔ binary (formula r) := by
  cases r with
  | feasible st => exact (existenceSpec n s st).trans (binary2 _)
  | extend st r j p => exact (extensionSpec n s st r j p).trans (binary2 _)
  | collision st r j => exact (twoSpec n s st r j).trans (binary2 _)
  | countBelow st v => exact (thresholdSpec n s st v).trans (binary3 _)
  | select st u p => exact (selectionSpec n s st u p).trans (binary3 _)

def width : Formula → ℕ
  | .inl q => q.a.width + q.b.width
  | .inr q => q.a.width + (q.b.width + q.c.width)

-- Exact polynomials for all quantified input wires, excluding the instance.
def firstW (L : ℕ) := 1 + (D L+2 + (D L+1) * (D L+D L+(D L+1)))
def challengeW (L w : ℕ) :=
  let row := D L + Hash.power L * w
  L+w + (row + (D L+1)*row)
def replyW (L u : ℕ) := u + (D L+1 + (Hash.power L+u))
def wiresNeeded : Request n s → ℕ
  | .feasible _ | .extend .. => size n s + (n+1)
  | .collision .. => size n s + size n s + (n+1)
  | .countBelow .. =>
    let L := size n s
    firstW L + (challengeW L 0 + replyW L (n+1))
  | .select .. =>
    let L := size n s
    let a := firstW L
    let b := challengeW L n
    let c := replyW L (n+1)
    L+(a+a) + ((n+1+(b+b)) + (c+c))

theorem exactWidth (r : Request n s) : width (formula r) = wiresNeeded r := by
  cases r <;> rfl

variable (M : UniformTM) (e : ℕ) (p : Bitstring m)
def implements : Formula → Prop
  | .inl q => Implements2 M e p q
  | .inr q => Implements3 M e p q

def quantified : Formula → Prop
  | .inl q => truth2 q.a.width q.b.width (compile M e p _)
  | .inr q => truth3 q.a.width q.b.width q.c.width (compile M e p _)

theorem preserves (q : Formula) (h : implements M e p q) :
    binary q ↔ quantified M e p q := by
  cases q with
  | inl q => exact (binary2 q).symm.trans (compile2 M e p q h)
  | inr q => exact (binary3 q).symm.trans (compile3 M e p q h)

theorem toCircuit (r : Request n s) (h : implements M e p (formula r)) :
    (answer r ↔ quantified M e p (formula r)) ∧
    (compile M e p (width (formula r))).size ≤ bound M e (m+wiresNeeded r) := by
  refine ⟨(exactBinary r).trans (preserves M e p _ h),?_⟩
  rw [exactWidth]
  exact polySize M e p _
end
end Median.Reduction
