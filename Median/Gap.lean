import Median.Cover
open Finset
namespace Median.Hash
variable {L : Nat}

def power (L : Nat) := 128*(L+1)
def flatten (L t : Nat) : (Fin t → Vec L) ≃ Vec (t*L) :=
  (Equiv.curry (Fin t) (Fin L) Bit).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bit))
def tuples (V : Finset (Vec L)) (t : Nat) :=
  (Fintype.piFinset (fun _ : Fin t => V)).image (flatten L t)

theorem tupleCount (V : Finset (Vec L)) (t : Nat) :
    (tuples V t).card = V.card^t := by
  rw [tuples,card_image_of_injective _ (flatten L t).injective,Fintype.card_piFinset]
  simp

theorem overhead (L : Nat) : (power L*L+1)*4 < 2^(8*(L+1)) := by
  induction L with
  | zero => decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; decide
    rw [show 8*(n+1+1) = 8*(n+1)+8 by omega,pow_add]
    unfold power at *
    have h : 1 ≤ n := by omega
    have u := Nat.mul_le_mul_left n h
    norm_num
    nlinarith

theorem amplify (L m M : Nat) (small : 16*m ≤ 15*M) (pos : 0 < M) :
    (power L*L+1)*(4*m^power L) < M^power L := by
  have h := Nat.pow_le_pow_left small (power L)
  rw [mul_pow,mul_pow] at h
  have b : 2^(8*(L+1))*15^power L ≤ 16^power L := by
    rw [show power L = 16*(8*(L+1)) by unfold power; omega,
        pow_mul 15,pow_mul 16,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have c : 2^(8*(L+1))*m^power L ≤ M^power L := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 15^power L by positivity)
    rw [← mul_assoc,mul_comm (15^power L)]
    exact (Nat.mul_le_mul_right _ b).trans h
  rw [← mul_assoc]
  by_cases hm : m = 0
  · subst m
    rw [zero_pow (show power L ≠ 0 by unfold power; omega),mul_zero]
    positivity
  have mp : 0 < m^power L := Nat.pow_pos (Nat.pos_of_ne_zero hm)
  exact (Nat.mul_lt_mul_of_pos_right (overhead L) mp).trans_le c

def certificate (V : Finset (Vec L)) (M : Nat) :=
  V = ∅ ∨ ∃ k, ∃ h : k ≤ power L*L+1, (power L*L+1)*2^k < M^power L ∧
    ∃ H, covers h (tuples V (power L)) H

theorem smallCert (V : Finset (Vec L)) (M : Nat) (pos : 0 < M) (small : 16*V.card ≤ 15*M) :
    certificate V M := by
  let A := tuples V (power L)
  have eq : A.card = V.card^power L := tupleCount _ _
  by_cases e : A.card = 0
  · left
    apply card_eq_zero.mp
    by_contra nz
    exact (pow_ne_zero _ nz) (eq.symm.trans e)
  right
  have lim : A.card ≤ 2^(power L*L) := by simpa [Vec,Bit,Fintype.card_fun,ZMod.card] using A.card_le_univ
  obtain ⟨k,h,lo,hi⟩ := scale _ (Nat.pos_of_ne_zero e) lim
  exact ⟨k,h,(Nat.mul_le_mul_left _ (hi.trans_eq (congrArg (4 * ·) eq))).trans_lt
    (amplify L _ _ small pos),coverExists h A lo⟩

theorem largeNoCert (V : Finset (Vec L)) (M : Nat) (pos : 0 < M) (large : M ≤ V.card) :
    ¬ certificate V M := by
  rintro (e|⟨k,h,b,H,c⟩)
  · simp [e] at large; omega
  have a := coverBound h _ _ c
  rw [tupleCount] at a
  exact (not_lt.mpr ((Nat.pow_le_pow_left large _).trans a)) b

end Median.Hash
