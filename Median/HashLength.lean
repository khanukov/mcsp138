import Median.GateLength
namespace Median.HashLength
open Straight Wire Parity Measure Ports CoverCode Hash Prenex
variable {L B K F G : ℕ} {z : Ref L}

def eqBill (L B K : ℕ) := 4+L*((B+K+15)+15)
theorem sameBound {y : Ref L} (a : R z B) (b : R y K) : m (same z y) ≤ eqBill L B K := by
  apply finM (f := fun i => eqw (z i) (y i)) (B := B+K+15) _ .land true
  intro i
  have := a i
  have := b i
  rw [eqw,mOp,idOp]
  omega

def hashBill (L B K : ℕ) := 20+L*((K+B+15)+15)+K
def KR (a : Key L) (K : ℕ) := R a.1 K ∧ R a.2 K
theorem hashBound {a : Key L} (h : R z B) (k : KR a K) : R (hashBit a z) (hashBill L B K) := by
  intro i
  have b : R (fun j => both (a.1 (diag i j)) (z j)) (K+B+15) := by
    intro j
    rw [both,mOp,idOp]
    have := k.1 (diag i j)
    have := h j
    omega
  have p := finM b .xor false
  have := k.2 i
  rw [hashBit,mOp,idOp,parity,hashBill]
  omega

def cutBill (L K F G : ℕ) := 4+(L+1)*((K+2*L+F+G+60)+15)
theorem cutBound {k : E} {f g : Fin (L+1) → E} (hk : m k ≤ K) (a : R f F) (b : R g G) :
    m (cutEq k f g) ≤ cutBill L K F G := by
  unfold cutEq cutBill conj both
  apply finM
  intro i
  have := lit i
  have := a i
  have := b i
  simp only [either,lew,eqw,mOp,idOp]
  omega

theorem hitBound (a : Seed L) (h : R z B) (j : Fin (L+2)) :
    m (hit (constant a) z j) ≤ cutBill L (2*j.val+2) (hashBill L B 4) 2 := by
  exact cutBound (lit _) (hashBound h (a := constant a) ⟨rFixed _,rFixed _⟩)
    (fun _ => mZero.le)

def budgetBill (L K : ℕ) := 4+(D L+2)*((K+2*D L+60)+15)
theorem budgetBound (L M : ℕ) {k : E} (h : m k ≤ K) :
    m (CoverCode.budget L M k) ≤ budgetBill L K := by
  unfold CoverCode.budget budgetBill
  apply le_trans (everyM (B := K+2*D L+60) ?_) (by rw [List.length_range])
  intro i hi
  rw [List.mem_range] at hi
  have := lit i
  have := mTT (decide ((D L+1)*2^i < M^power L))
  simp only [either,neg,eqw,mOp,idOp,mZero]
  omega

def refBill (A k : ℕ) := 2*A+2*k+12
def shiftBill (A d : ℕ) := A+2*d+10
def indexBill (A J w : ℕ) := A+J+2*w+20
def numberBill (A K w : ℕ) := 9+w*(2*A+2*w+12+18)+K
def longBill (n A : ℕ) := numberBill A (2*n+6) (n+1)
def keyBill (A L : ℕ) :=
  refBill A (L+L) + refBill (shiftBill A (L+L)) (L+1)
theorem keyBound {v : V} (h : Fits v B) (L : ℕ) : KR (key L v) (keyBill B L) := by
  exact ⟨fun i => (atRef h (L+L) i).trans (Nat.le_add_right _ _),
    fun i => (atRef (shifted h (L+L)) (L+1) i).trans (Nat.le_add_left _ _)⟩

theorem longBound {v : V} (h : Fits v B) (n : ℕ) : m (long n v) ≤ longBill n B :=
  atNum h (litPow' n) _

abbrev Bill := ℕ → ℕ → ℕ → ℕ
def Rated (f : Check L) (P : Bill) :=
  ∀ {z v a B V J}, R z B → Fits v V → m a ≤ J → m (f z v a) ≤ P B V J
def componentBill (P : Bill) (L w A J T : ℕ) :=
  P (refBill (indexBill A J L) L) (indexBill (shiftBill A (D L)) J w) T

theorem componentBound {f : Check L} {P : Bill} (h : Rated f P)
    {v : V} (b : Fits v B) {j a : E} (c : m j ≤ K) (d : m a ≤ F) (w : ℕ) :
    m (component L w f v j a) ≤ componentBill P L w B K F :=
  h (atRef (indexed b c L) L) (indexed (shifted b _) c w) d
end Median.HashLength
