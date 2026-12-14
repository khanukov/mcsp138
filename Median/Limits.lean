import Median.Stopping
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Archimedean
open Filter Topology Finset
namespace Median.Hash
noncomputable section
variable {L : Nat} (f : Vec L → Table) (t : Table) (N : Nat)

abbrev tapes (L j : Nat) := Fintype.card (Seed L)^j
def mean (v : Space L) (j : Nat) : ℝ := (cost f t N v j : ℝ) / tapes L j
def survival (v : Space L) (j : Nat) : ℝ := (unfinished f t N v j : ℝ) / tapes L j

theorem posTapes (j : Nat) : (0:ℝ) < tapes L j := by
  unfold tapes
  rw [bits]
  positivity

theorem diesOut (v : Space L) : Tendsto (survival f t N v) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (32*(3*(L:ℝ)+1)/3))
  · exact Eventually.of_forall fun j => by unfold survival; positivity
  filter_upwards [eventually_gt_atTop 0] with j hj
  unfold survival
  rw [div_le_div_iff₀ (posTapes j) (by positivity)]
  have b : (j:ℝ) * (3*(unfinished f t N v j:ℝ)) ≤ 32*(3*(L:ℝ)+1)*(tapes L j:ℝ) := by
    exact_mod_cast tailBound f t N v j
  linarith

theorem costMono (v : Space L) (j : Nat) :
    cost f t N v j * Fintype.card (Seed L) ≤ cost f t N v (j+1) := by
  induction j generalizing v with
  | zero => simp [cost]
  | succ j ih =>
    simp only [cost]
    split
    · rw [add_mul,← pow_succ,sum_mul]
      exact Nat.add_le_add_left (sum_le_sum fun s _ => ih _) _
    simp

theorem meanLimit (v : Space L) :
    ∃ E : ℝ, Tendsto (mean f t N v) atTop (𝓝 E) ∧ E ≤ 32*(3*(L:ℝ)+1)/3 := by
  have mono : Monotone (mean f t N v) := by
    apply monotone_nat_of_le_succ
    intro j
    unfold mean
    rw [div_le_div_iff₀ (posTapes j) (posTapes (j+1))]
    have a := Nat.mul_le_mul_right (tapes L j) (costMono f t N v j)
    have b : cost f t N v j * tapes L (j+1) ≤ cost f t N v (j+1) * tapes L j := by
      unfold tapes at *
      rw [pow_succ',← mul_assoc]
      exact a
    exact_mod_cast b
  have bound : ∀ y ∈ Set.range (mean f t N v), y ≤ 32*(3*(L:ℝ)+1)/3 := by
    rintro _ ⟨j,rfl⟩
    unfold mean
    rw [div_le_div_iff₀ (posTapes j) (by norm_num),mul_comm]
    exact_mod_cast (expected f t N v j).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (fuelBound v)))
  exact ⟨_,tendsto_atTop_ciSup mono ⟨_,bound⟩,csSup_le (Set.range_nonempty _) bound⟩
end
end Median.Hash
