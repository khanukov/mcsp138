import Median.Circuit
namespace Median.Straight
open Hash
-- Straight-line word instructions. There is no callback, oracle, or machine parameter.
-- Each port reads a single bit. The local register file is append-only.
abbrev Inputs := ℕ → ℕ → Bool
inductive Op where
  | add | mul | rem | snoc | bit | eq | lt | le | land | lor | xor
  deriving Repr, DecidableEq

def flag (x : ℕ) := x != 0
def oper : Op → ℕ → ℕ → ℕ
  | .add, a,b => a+b
  | .mul, a,b => a*b
  | .rem, a,b => a%b
  | .snoc, a,b => 2*a + (flag b).toNat
  | .bit, a,b => (a.testBit b).toNat
  | .eq, a,b => (a == b).toNat
  | .lt, a,b => (decide (a < b)).toNat
  | .le, a,b => (decide (a ≤ b)).toNat
  | .land, a,b => (flag a && flag b).toNat
  | .lor, a,b => (flag a || flag b).toNat
  | .xor, a,b => (flag a ^^ flag b).toNat

inductive E where
  | val (v : ℕ)
  | port (p : ℕ) (i : E)
  | reg (i : E)
  | op (o : Op) (a b : E)
  | mux (c a b : E)
  | push (v k : E)
  | clear (k : E)
  deriving Repr

def ev (x : Inputs) (r : List Bool) : E → ℕ
  | .val v => v
  | .port p i => (x p (ev x r i)).toNat
  | .reg i => (r.getD (ev x r i) false).toNat
  | .op o a b => oper o (ev x r a) (ev x r b)
  | .mux c a b => if flag (ev x r c) then ev x r a else ev x r b
  | .push v k => ev x (r ++ [flag (ev x r v)]) k
  | .clear k => ev x [] k

def Holds (x : Inputs) (e : E) (v : ℕ) := ∀ r, ev x r e = v
def Truth (x : Inputs) (e : E) (p : Prop) := ∀ r, flag (ev x r e) = true ↔ p
def test (x : Inputs) (r : List Bool) (e : E) := flag (ev x r e)
def neg (e : E) := E.op .eq e (.val 0)
def both := E.op .land
def either := E.op .lor
def eqw := E.op .eq
def ltw := E.op .lt
def lew := E.op .le
def tt (b : Bool) := E.val b.toNat

@[simp] theorem flagBit (b : Bool) : flag b.toNat = b := by cases b <;> rfl
@[simp] theorem flagZero (v : ℕ) : (v == 0) = !(flag v) := by cases v <;> rfl
@[simp] theorem testAnd (x : Inputs) (r : List Bool) (a b : E) :
    test x r (both a b) = (test x r a && test x r b) := by simp [test,both,ev,oper]
@[simp] theorem testOr (x : Inputs) (r : List Bool) (a b : E) :
    test x r (either a b) = (test x r a || test x r b) := by simp [test,either,ev,oper]
@[simp] theorem testNeg (x : Inputs) (r : List Bool) (a : E) :
    test x r (neg a) = !(test x r a) := by simp [test,neg,ev,oper]
@[simp] theorem testEq (x : Inputs) (r : List Bool) (a b : E) :
    test x r (eqw a b) = (ev x r a == ev x r b) := by simp [test,eqw,ev,oper]
@[simp] theorem testLt (x : Inputs) (r : List Bool) (a b : E) :
    test x r (ltw a b) = decide (ev x r a < ev x r b) := by simp [test,ltw,ev,oper]
@[simp] theorem testLe (x : Inputs) (r : List Bool) (a b : E) :
    test x r (lew a b) = decide (ev x r a ≤ ev x r b) := by simp [test,lew,ev,oper]
@[simp] theorem testVal (x : Inputs) (r : List Bool) (a : Bool) :
    test x r (tt a) = a := by simp [test,tt,ev]
@[simp] theorem testMux (x : Inputs) (r : List Bool) (a b c : E) :
    test x r (.mux a b c) = if test x r a then test x r b else test x r c := by
  simp [test,ev,apply_ite flag]
@[simp] theorem evVal (x : Inputs) (r : List Bool) (a : ℕ) : ev x r (.val a) = a := rfl

def every (l : List ℕ) (f : ℕ → E) : E := l.foldr (fun i b => both (f i) b) (tt true)

theorem everyEv (x : Inputs) (r : List Bool) (l : List ℕ) (f : ℕ → E) :
    test x r (every l f) = l.all (fun i => test x r (f i)) := by
  induction l with
  | nil => simp [every]
  | cons i l ih =>
    change test x r (both (f i) (every l f)) = _
    simp [ih]

abbrev Ref (L : ℕ) := Fin L → E
def Represents {L} (x : Inputs) (z : Ref L) (v : Vec L) := ∀ i, Holds x (z i) (v i).val
def fixed {L} (v : Vec L) : Ref L := fun i => .val (v i).val
theorem fixedRep {L} (x : Inputs) (v : Vec L) : Represents x (fixed v) v := fun _ _ => rfl

def field {L} (z : Ref L) (p : ℕ) : ℕ → E
| 0 => .val 0
| j+1 => .op .snoc (field z p j) (if h : p+j < L then z ⟨p+j,h⟩ else .val 0)

theorem bitFlag (b : Bit) : (flag b.val).toNat = b.val := by
  exact (show ∀ b : Bit, (flag b.val).toNat = b.val by decide) b

theorem fieldEv {L} {x : Inputs} {z : Ref L} {v : Vec L} (h : Represents x z v)
    (p w : ℕ) (r : List Bool) : ev x r (field z p w) = Circuit.read v p w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [field,Circuit.read,ev,oper,ih]
    split
    · rw [h _ r,bitFlag]
    · rfl
end Median.Straight
