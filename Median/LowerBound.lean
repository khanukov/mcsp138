import Median.Shatter
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Pnp3.ComplexityInterfaces
namespace Median.LowerBound
open Circuit Shatter
noncomputable section
open scoped Classical

variable {n s H d : ℕ}
abbrev Plan (n s : ℕ) := List Bool → Code n s

-- Histories are in reverse chronological order. Only charge a change
-- between consecutive commitments, even if several intermediate edits occur.
def edge (P : Plan n s) (p : List Bool) (b : Bool) : ℕ :=
  if P p = P (b :: p) then 0 else 1

def changes (P : Plan n s) : {d : ℕ} → List Bool → Bitstring d → ℕ
  | 0, _, _ => 0
  | _+1, p, u => edge P p (u 0) + changes P (u 0 :: p) (Fin.tail u)

def target (H : ℕ) (x : Code n s) : Bitstring H := fun i => table n s x i.val

def Follows (x : Code n s) (p : List Bool) :=
  ∀ i : Fin p.length, p.reverse.get ⟨i.val,by simp⟩ = table n s x i.val

-- Consistency is required only on realizable histories with a next bit.
def Proper (P : Plan n s) :=
  ∀ x : Code n s, valid n s x = true → ∀ p : List Bool, p.length < 2^n →
    Follows x p → valid n s (P p) = true ∧ Follows (P p) p

theorem newest (h : Full n s H) {P : Plan n s} (hp : Proper P)
    (p : List Bool) (b : Bool) (l : p.length < H) :
    table n s (P (b :: p)) p.length = b := by
  let u : Bitstring H := fun i => (b :: p).reverse.getD i.val false
  obtain ⟨x,v,g⟩ := h.2 u
  have f : Follows x (b :: p) := by
    intro i
    have hi : i.val < H := lt_of_lt_of_le i.isLt (by simpa using l)
    rw [g ⟨i.val,hi⟩]
    simp [u,List.getD,show i.val < (b :: p).reverse.length by simp]
  have q := (hp x v (b :: p) (by have := h.1; simp; omega) f).2 ⟨p.length,by simp⟩
  simpa using q.symm

theorem fork (h : Full n s H) {P : Plan n s} (hp : Proper P)
    (p : List Bool) (l : p.length < H) :
    1 ≤ edge P p true + edge P p false := by
  have a := newest h hp p true l
  have b := newest h hp p false l
  unfold edge
  split_ifs with u v <;> try omega
  rw [← u] at a
  rw [← v] at b
  simp [a] at b

theorem strings (k : ℕ) : Fintype.card (Bitstring k) = 2^k := by
  simp [Bitstring,Pnp3.Internal.PsubsetPpoly.Complexity.Bitstring,
    Pnp3.Internal.PsubsetPpoly.Boolcube.Bitstring,Fintype.card_fun]

theorem average (h : Full n s H) {P : Plan n s} (hp : Proper P)
    (p : List Bool) (l : p.length + d ≤ H) :
    d*2^d ≤ 2 * ∑ u : Bitstring d, changes P p u := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    have t := ih (true::p) (by simp; omega)
    have f := ih (false::p) (by simp; omega)
    have e := Nat.mul_le_mul_left (2^d) (fork h hp p (by omega))
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Bool)),
      Fintype.sum_prod_type,Fintype.sum_bool]
    have step (b : Bool) (v : Bitstring d) :
        changes P p ((Fin.consEquiv (fun _ : Fin (d+1) => Bool)) (b,v)) =
        edge P p b + changes P (b :: p) v := by
      change changes P p (Fin.cons b v) = _
      rw [changes, Fin.cons_zero,Fin.tail_cons]
    simp only [step,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,strings,
      smul_eq_mul,pow_succ]
    nlinarith only [t,f,e]

theorem opposite (h : Full n s H) {P : Plan n s} (hp : Proper P)
    (p : List Bool) (l : p.length + d ≤ H) :
    ∃ u : Bitstring d, d ≤ changes P p u := by
  induction d generalizing p with
  | zero => exact ⟨Fin.elim0,Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨b,hb⟩ : ∃ b, 1 ≤ edge P p b := by
      have e := fork h hp p (by omega)
      by_cases u : 1 ≤ edge P p true
      · exact ⟨true,u⟩
      exact ⟨false,by omega⟩
    obtain ⟨v,hv⟩ := ih (b::p) (by simp; omega)
    refine ⟨Fin.cons b v,?_⟩
    rw [changes,Fin.cons_zero,Fin.tail_cons]
    omega

theorem atMost (P : Plan n s) (p : List Bool) (u : Bitstring d) :
    changes P p u ≤ d := by
  induction d generalizing p with
  | zero => simp [changes]
  | succ d ih =>
    rw [changes]
    have := ih (u 0::p) (Fin.tail u)
    unfold edge
    split <;> omega

-- For positive n this is ceil(sqrt(n)), including perfect squares.
def r (n : ℕ) := (n-1).sqrt + 1
def budget (n : ℕ) := 2^(r n)

theorem regime (big : 226 ≤ n) :
    16 ≤ r n ∧ 2*r n ≤ n ∧ n ≤ r n * r n ∧ (r n-1)*(r n-1) < n := by
  have a : 15 ≤ (n-1).sqrt := Nat.le_sqrt.mpr (by omega)
  have b := Nat.lt_succ_sqrt (n-1)
  have c := Nat.sqrt_le (n-1)
  unfold r
  simp only [Nat.add_sub_cancel]
  have p : 2 * ((n-1).sqrt + 1) ≤ (n-1).sqrt * (n-1).sqrt := by nlinarith
  rw [Nat.succ_eq_add_one] at b
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem detLower (big : 226 ≤ n) (P : Plan n (budget n)) (hp : Proper P) :
    ∃ H < 2^n, ∃ x : Code n (budget n), valid n (budget n) x = true ∧
      size n (budget n) ≤ 192 * changes P [] (target H x) := by
  obtain ⟨a,b,c,_⟩ := regime big
  obtain ⟨H,h,z⟩ := fullPrefix _ a b c
  obtain ⟨u,hu⟩ := opposite (d := H) h hp [] (by simp)
  obtain ⟨x,v,g⟩ := h.2 u
  refine ⟨H,h.1,x,v,?_⟩
  rw [show target H x = u from funext g]
  exact z.trans (Nat.mul_le_mul_left _ hu)

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

-- The random tape can have any law. Only measurability of the finite costs
-- is needed. Finiteness of the integral follows from the deterministic bound.
theorem fixedPrefix (h : Full n s H) (P : Ω → Plan n s)
    (hp : ∀ᵐ ω ∂μ, Proper (P ω))
    (hm : ∀ u : Bitstring H, AEStronglyMeasurable (fun ω => (changes (P ω) [] u : ℝ)) μ) :
    ∃ u : Bitstring H, (H : ℝ) ≤ 2 * ∫ ω, (changes (P ω) [] u : ℝ) ∂μ := by
  let f (u : Bitstring H) (ω : Ω) : ℝ := changes (P ω) [] u
  have hi (u : Bitstring H) (_ : u ∈ Finset.univ) : Integrable (f u) μ := by
    apply (integrable_const (H:ℝ)).mono' (hm u)
    apply ae_of_all
    intro ω
    simpa using (show (changes (P ω) [] u : ℝ) ≤ H by exact_mod_cast atMost (P ω) [] u)
  have e : (∑ _ : Bitstring H, (H:ℝ)) ≤ ∑ u : Bitstring H, 2 * ∫ ω, f u ω ∂μ := by
    rw [← Finset.mul_sum,← integral_finset_sum _ hi, ← integral_const_mul]
    have l := integral_mono_ae (μ := μ) (integrable_const ((H:ℝ)*2^H))
      ((integrable_finset_sum _ hi).const_mul 2) (hp.mono (fun ω g => by
        have v := average (d := H) h g [] (by simp)
        change (H:ℝ)*2^H ≤ 2 * ∑ u : Bitstring H, (changes (P ω) [] u : ℝ)
        exact_mod_cast v))
    rw [integral_const, measureReal_univ_eq_one, one_smul] at l
    simpa [strings,mul_comm] using l
  obtain ⟨u,_,hu⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty e
  exact ⟨u,hu⟩

theorem randomLower (big : 226 ≤ n) (P : Ω → Plan n (budget n))
    (hp : ∀ᵐ ω ∂μ, Proper (P ω))
    (hm : ∀ H < 2^n, ∀ u : Bitstring H,
      AEStronglyMeasurable (fun ω => (changes (P ω) [] u : ℝ)) μ) :
    ∃ H < 2^n, ∃ x : Code n (budget n), valid n (budget n) x = true ∧
      (size n (budget n) : ℝ) ≤
        384 * ∫ ω, (changes (P ω) [] (target H x) : ℝ) ∂μ := by
  obtain ⟨a,b,c,_⟩ := regime big
  obtain ⟨H,h,z⟩ := fullPrefix _ a b c
  obtain ⟨u,hu⟩ := fixedPrefix μ h P hp (hm H h.1)
  obtain ⟨x,v,g⟩ := h.2 u
  refine ⟨H,h.1,x,v,?_⟩
  rw [show target H x = u from funext g]
  have l : (size n (budget n) : ℝ) ≤ 192 * (H:ℝ) := by exact_mod_cast z
  linarith
end
end Median.LowerBound
