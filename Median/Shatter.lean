import Median.Transfer
open Pnp3.ComplexityInterfaces
namespace Median.Shatter
open Circuit Transfer Synthesis
noncomputable section
variable {n s a b : ℕ}

def lo (h : a+b < n) (i : Fin a) : Fin n := ⟨i.val,by omega⟩
def hi (h : a+b < n) (j : Fin b) : Fin n := ⟨a+j.val,by omega⟩

def split (h : a+b < n) (i : Fin (2^(a+b))) : Bitstring b × Bitstring a :=
  (fun j => bits n i (hi h j), fun j => bits n i (lo h j))

theorem splitInj (h : a+b < n) : Function.Injective (split h) := by
  intro x y e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases d : i < a+b
  · by_cases l : i < a
    · exact congrFun (congrArg Prod.snd e) ⟨i,l⟩
    have u : x.val.testBit (a+(i-a)) = y.val.testBit (a+(i-a)) :=
      congrFun (congrArg Prod.fst e) ⟨i-a,by omega⟩
    rwa [Nat.add_sub_of_le (by omega : a ≤ i)] at u
  have z (p : Fin (2^(a+b))) : p.val.testBit i = false := by
    have r := Nat.testBit_mod_two_pow p.val (a+b) i
    simpa [Nat.mod_eq_of_lt p.isLt,d] using r
  rw [z,z]

def Full (n s H : ℕ) :=
  H < 2^n ∧ ∀ t : Bitstring H, ∃ x : Code n s, valid n s x = true ∧
    ∀ j : Fin H, table n s x j.val = t j

theorem shatter (h : a+b < n) (cost : 2^(2^a)*(5*2^a) + 4*2^b ≤ s) :
    Full n s (2^(a+b)) := by
  have lt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h
  refine ⟨lt,fun t => ?_⟩
  let f : Bitstring b → Blocks a := fun y z => t (Function.invFun (split h) (y,z))
  obtain ⟨x,v,g⟩ := transfer (columns (lo h) (hi h) f) ((columnsCost _ _ f).trans cost)
  refine ⟨x,v,fun i => ?_⟩
  rw [g _ (lt_trans i.isLt lt),columnsEval]
  exact congrArg t (Function.leftInverse_invFun (splitInj h) i)

theorem tenLinear (k : ℕ) (d : 8 ≤ k) : 10*k ≤ 2^k := by
  induction k, d using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; omega

theorem quadratic (k : ℕ) (d : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, d using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ]; nlinarith

theorem params (r : ℕ) (large : 16 ≤ r) (room : 2*r ≤ n) :
    ∃ a b : ℕ, a+b < n ∧ 2^(2^a)*(5*2^a)+4*2^b ≤ 2^r ∧ 2^r*r ≤ 32*2^(a+b) := by
  let a := (r/2).log2
  let b := r-3
  have u : 2^a ≤ r/2 := Nat.log2_self_le (by omega)
  have d : r/2 < 2^(a+1) := Nat.lt_log2_self
  have d8 : 8 ≤ 2^a := by
    by_contra! q
    have l : a < 3 := by
      by_contra! g
      exact not_lt.mpr (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) g) q
    have e : 2^(a+1) ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ar : a < 2^a := Nat.lt_two_pow_self
  have sum : a+b < n := by unfold b; omega
  have e : 2^r = 2^b*8 := by
    rw [show r = b+3 by unfold b; omega,pow_add]
    rfl
  refine ⟨a,b,sum,?_,?_⟩
  · have g : 2^(2^a)*2^(2^a) ≤ 2^r := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have small : 2*(2^(2^a)*(5*2^a)) ≤ 2^r := by
      apply le_trans _ g
      simpa only [mul_left_comm (2:ℕ) (2^(2^a)),← mul_assoc (2:ℕ) 5] using
        (show 2*(2^(2^a)*(5*2^a)) ≤ 2^(2^a)*2^(2^a) by
          rw [mul_left_comm,← mul_assoc 2 5]; exact Nat.mul_le_mul_left _ (tenLinear _ d8))
    omega
  · rw [pow_succ] at d
    rw [e,pow_add]
    have g := Nat.mul_le_mul_left (2^b) (show r ≤ 4*2^a by omega)
    nlinarith only [g]

theorem widthBudget (r : ℕ) (large : 16 ≤ r) (upper : n ≤ r*r) :
    size n (2^r) ≤ 6*(2^r*r) := by
  have q := quadratic r (by omega)
  have cap : width n (2^r) ≤ r+2 := by
    unfold width
    have h : 1 < 2^r := by nlinarith
    have p : n+2^r+1 < 2^(r+2) := by rw [pow_add]; omega
    have z := Nat.log2_self_le (by omega : n+2^r+1 ≠ 0)
    by_contra! bad
    exact not_lt.mpr (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show r+2 ≤ (n+2^r+1).log2 by omega)) (z.trans_lt p)
  have h : 16 ≤ 2^r := by nlinarith
  unfold size
  have y := Nat.mul_le_mul_left (2^r) cap
  nlinarith

theorem fullPrefix (r : ℕ) (large : 16 ≤ r) (room : 2*r ≤ n) (upper : n ≤ r*r) :
    ∃ H, Full n (2^r) H ∧ size n (2^r) ≤ 192*H := by
  obtain ⟨a,b,h,u,l⟩ := params r large room
  exact ⟨_,shatter h u,by have := widthBudget r large upper; omega⟩
end
end Median.Shatter
