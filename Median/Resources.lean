import Median.Size

namespace Median.Resources
open Straight Measure Wire
-- The evaluator uses one unit for each word instruction. A conditional may
-- skip its other branch. Count both to make the estimate input independent.
def ops : E → ℕ
| .val _ => 1
| .port _ i | .reg i | .clear i => 1 + ops i
| .op _ a b | .push a b => 1 + ops a + ops b
| .mux a b c => 1 + ops a + ops b + ops c

theorem visits (e : E) : ops e ≤ m e := by
  induction e <;> simp only [ops,mVal,mPort,mReg,mClear,mOp,mPush,mMux] <;> omega

def bits (v : ℕ) := v.log2+1

theorem literalBound (v : ℕ) : v < 2^(numeral v).length := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rw [numeral]
    split
    next h => simp [h]
    have a := ih (v/2) (by omega)
    simp only [List.length_cons,pow_succ]
    omega

theorem boolBound (b : Bool) {k : ℕ} (h : 0 < k) : b.toNat < 2^k := by
  have u : 2^1 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) h
  cases b <;> simp ; omega

theorem opBound (o : Op) {a b i j : ℕ} (u : a < 2^i) (v : b < 2^j) :
    oper o a b < 2^(5+idOp o+i+j) := by
  have l : 2^(i+1) ≤ (2:ℕ)^(5+idOp o+i+j) := Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2^(j+1) ≤ (2:ℕ)^(5+idOp o+i+j) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at l r
  cases o <;> rw [oper]
  · omega
  · have z := Nat.mul_lt_mul_of_lt_of_lt u v
    rw [← pow_add] at z
    exact z.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · have := Nat.mod_le a b; omega
  · have t : (flag b).toNat ≤ 1 := by cases flag b <;> decide
    omega
  all_goals exact boolBound _ (by omega)

theorem outBound (x : Inputs) (r : List Bool) (e : E) :
    ev x r e < 2^m e := by
  induction e generalizing r with
  | val v =>
    rw [ev,mVal]
    exact (literalBound v).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  | port p i ih => rw [ev,mPort]; exact boolBound _ (by omega)
  | reg i ih => rw [ev,mReg]; exact boolBound _ (by omega)
  | op o a b ia ib => rw [ev,mOp]; exact opBound o (ia r) (ib r)
  | mux c a b ic ia ib =>
    rw [ev,mMux]
    split
    · exact (ia r).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (ib r).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  | push v k iv ik =>
    rw [ev,mPush]
    exact (ik _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  | clear k ih =>
    rw [ev,mClear]
    exact (ih []).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

-- Includes every intermediate evaluation, even a branch which could be skipped.
def peak (x : Inputs) (r : List Bool) (e : E) : ℕ :=
  max (bits (ev x r e)) (max r.length (match e with
    | .val _ => 0
    | .port _ i | .reg i => peak x r i
    | .op _ a b => max (peak x r a) (peak x r b)
    | .mux a b c => max (peak x r a) (max (peak x r b) (peak x r c))
    | .push a b => max (peak x r a) (peak x (r ++ [test x r a]) b)
    | .clear i => peak x [] i))
termination_by e

theorem positive (e : E) : 0 < m e := (show 0 < ops e by cases e <;> simp [ops]).trans_le (visits e)

theorem valueBits (x : Inputs) (r : List Bool) (e : E) : bits (ev x r e) ≤ m e := by
  have p := positive e
  by_cases h : ev x r e = 0
  · simpa [bits,h] using p
  exact (Nat.log2_lt h).mpr (outBound x r e)

theorem peakBound (x : Inputs) (r : List Bool) (e : E) : peak x r e ≤ r.length + m e := by
  induction e generalizing r with
  | val v =>
    rw [peak]
    exact max_le ((valueBits _ _ _).trans (Nat.le_add_left _ _))
      (max_le (Nat.le_add_right _ _) (Nat.zero_le _))
  | port _ i ih | reg i ih =>
    rw [peak]
    refine max_le ((valueBits _ _ _).trans (Nat.le_add_left _ _)) (max_le (Nat.le_add_right _ _) ?_)
    have h := ih r
    simp only [mPort,mReg]
    omega
  | op o a b ia ib =>
    rw [peak]
    refine max_le ((valueBits _ _ _).trans (Nat.le_add_left _ _)) (max_le (Nat.le_add_right _ _) ?_)
    have := ia r
    have := ib r
    rw [mOp]; exact max_le (by omega) (by omega)
  | mux c a b ic ia ib =>
    rw [peak]
    refine max_le ((valueBits _ _ _).trans (Nat.le_add_left _ _)) (max_le (Nat.le_add_right _ _) ?_)
    have := ic r
    have := ia r
    have := ib r
    rw [mMux]; exact max_le (by omega) (max_le (by omega) (by omega))
  | push a b ia ib =>
    rw [peak]
    refine max_le ((valueBits _ _ _).trans (Nat.le_add_left _ _)) (max_le (Nat.le_add_right _ _) ?_)
    have := ia r
    have h := ib (r ++ [test x r a])
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    rw [mPush]; exact max_le (by omega) (by omega)
  | clear i ih =>
    rw [peak]
    refine max_le ((valueBits _ _ _).trans (Nat.le_add_left _ _)) (max_le (Nat.le_add_right _ _) ?_)
    have h := ih []
    rw [List.length_nil] at h
    rw [mClear]; omega

theorem matrixBudget {n s : ℕ} (q : Reduction.Request n s) (pos : Circuit.startPos n s (Size.state q) ≤ 2^n)
    (x : Inputs) :
    let job := Fixed.emit q
    let B := Size.total n s
    (write job).length ≤ B ∧ ops job.body ≤ B ∧ peak x [] job.body ≤ B := by
  have a := Size.queryLength q pos
  have b := visits (Fixed.emit q).body
  have c := peakBound x [] (Fixed.emit q).body
  dsimp only
  refine ⟨a,?_⟩
  simp only [write,List.length_append] at a
  simp only [m,List.length_nil] at b c
  omega
end Median.Resources
