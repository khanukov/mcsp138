import Median.Scan
open Filter Topology Finset
namespace Median.Circuit
open Hash
open scoped Classical
noncomputable section
variable (n s : Nat) (t : Table)

theorem longer (st : State n s) (ss : List (Coins n s)) (r : Coins n s) :
    (machine n s (rebuildR n s) t st ss).2 ≤
    (machine n s (rebuildR n s) t st (ss ++ [r])).2 := by
  induction ss generalizing st with
  | nil =>
    rw [List.nil_append,machine,machine]
    split
    · simp only; omega
    exact le_rfl
  | cons a ss ih =>
    rw [List.cons_append,machine,machine]
    split
    · simp only
      apply Nat.add_le_add_left
      cases h : (rebuildR n s st a).1 with
      | none => exact ih _
      | some x =>
        simp only
        split
        · exact ih _
        exact le_rfl
    exact le_rfl

def sumCalls (j : Nat) :=
  ∑ u : Fin j → Coins n s, (machine n s (rebuildR n s) t none (List.ofFn u)).2

theorem aggregateMono (j : Nat) :
    sumCalls n s t j * Fintype.card (Coins n s) ≤ sumCalls n s t (j+1) := by
  let g := fun u : Fin (j+1) → Coins n s =>
      (machine n s (rebuildR n s) t none (List.ofFn u)).2
  change _ ≤ ∑ u, g u
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (j+1) => Coins n s)),Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Coins n s, sumCalls n s t j := by rw [sum_const,card_univ,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      apply sum_le_sum
      intro u _
      unfold g
      rw [List.ofFn_succ']
      simpa [Fin.snocEquiv,List.concat_eq_append] using longer n s t none (List.ofFn u) r

def queryMean (j : Nat) : ℝ := (sumCalls n s t j : ℝ) / tapes (size n s) j

theorem expectedQueries :
    ∃ E : ℝ, Tendsto (queryMean n s t) atTop (𝓝 E) ∧
      3*E ≤ (2*(size n s:ℝ)+3)*(32*(3*(size n s:ℝ)+1))+3 := by
  have mono : Monotone (queryMean n s t) := by
    apply monotone_nat_of_le_succ
    intro j
    unfold queryMean
    rw [div_le_div_iff₀ (posTapes j) (posTapes (j+1))]
    have a := Nat.mul_le_mul_right (tapes (size n s) j) (aggregateMono n s t j)
    have b : sumCalls n s t j * tapes (size n s) (j+1) ≤
        sumCalls n s t (j+1) * tapes (size n s) j := by
      unfold tapes at *
      rw [pow_succ',← mul_assoc]
      exact a
    exact_mod_cast b
  let C : ℝ := (2*(size n s:ℝ)+3)*(32*(3*(size n s:ℝ)+1))+3
  have bound : ∀ y ∈ Set.range (queryMean n s t), y ≤ C/3 := by
    rintro _ ⟨j,rfl⟩
    unfold queryMean C sumCalls
    rw [div_le_div_iff₀ (posTapes j) (by norm_num),mul_comm]
    exact_mod_cast totalExpectedCalls n s t j
  refine ⟨_,tendsto_atTop_ciSup mono ⟨_,bound⟩,?_⟩
  have z : (⨆ j, queryMean n s t j) ≤ C/3 := csSup_le (Set.range_nonempty _) bound
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<3),mul_comm] at z
  exact z

def failure (j : Nat) : ℝ :=
  ((∑ u : Fin j → Coins n s, if (machine n s (rebuildR n s) t none
    (List.ofFn u)).1 = none then 1 else 0 : Nat) : ℝ) / tapes (size n s) j

theorem almostSure : Tendsto (failure n s t) atTop (𝓝 0) := by
  have h : failure n s t = survival (table n s) t (2^n) (initial n s) := by
    funext j
    unfold failure survival
    rw [← actualTimeout]
    simp only [late,randRefines]
  rw [h]
  exact diesOut _ _ _ _

theorem mainDet :
    let x := machine n s (det n s) t none (List.replicate (3*size n s+1) ())
    x.1 ≠ none ∧ correct n s t x.1 ∧ x.2 ≤ (2*size n s+1)*(3*size n s+1)+1 :=
  ⟨(detCorrect n s t).1,(detCorrect n s t).2,by
    simpa using detCalls n s t none (List.replicate (3*size n s+1) ())⟩

theorem mainRandom :
    (∀ ss, correct n s t (machine n s (rebuildR n s) t none ss).1) ∧
    Tendsto (failure n s t) atTop (𝓝 0) ∧
    ∃ E : ℝ, Tendsto (queryMean n s t) atTop (𝓝 E) ∧
      3*E ≤ (2*(size n s:ℝ)+3)*(32*(3*(size n s:ℝ)+1))+3 :=
  ⟨randCorrect n s t,almostSure n s t,expectedQueries n s t⟩
end
end Median.Circuit
