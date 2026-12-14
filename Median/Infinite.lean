import Median.IID
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Median.Infinite
open Circuit Hash Guarantees Oracle IID
open scoped Classical
noncomputable section
variable (n s : ℕ) (xs : Word)

abbrev Stream := ℕ → Coins n s
def report (j : ℕ) (w : Stream n s) := outcome n s xs (List.ofFn (IID.take j w))
def total (w : Stream n s) : ℝ≥0∞ := ⨆ j, ((report n s xs j w).2 : ℝ≥0∞)

theorem timeoutLaw (j : ℕ) :
    law (size n s) {w | (report n s xs j w).1 = none} = ENNReal.ofReal (tail n s xs j) :=
  prob j (fun u => (outcome n s xs (List.ofFn u)).1 = none)

theorem stops (h : xs.length = 2^n) :
    ∀ᵐ w ∂law (size n s), ∃ j, (report n s xs j w).1 ≠ none := by
  rw [ae_iff]
  have a := ENNReal.tendsto_ofReal (lasVegas n s xs h).1
  rw [ENNReal.ofReal_zero] at a
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto a
  apply Eventually.of_forall
  intro j
  rw [← timeoutLaw]
  apply measure_mono
  intro w hw
  exact not_not.mp (fun v => hw ⟨j,v⟩)

theorem stable (t : Table) (st : State n s) (rs : List (Coins n s)) (r : Coins n s)
    (h : (machine n s (rebuildR n s) t st rs).1 ≠ none) :
    machine n s (rebuildR n s) t st (rs ++ [r]) = machine n s (rebuildR n s) t st rs := by
  induction rs generalizing st with
  | nil =>
    rw [machine] at h
    rw [List.nil_append,machine,machine]
    split
    · simp_all
    · rfl
  | cons a rs ih =>
    rw [machine] at h
    rw [List.cons_append,machine,machine]
    split
    next hp =>
      simp only [if_pos hp] at h ⊢
      cases e : (rebuildR n s st a).1 with
      | none => simp only [e] at h; rw [ih _ h]
      | some v =>
        simp only [e] at h
        simp only
        split
        next e' => simp only [dif_pos e'] at h; rw [ih _ h]
        rfl
    rfl

theorem stableAfter (h : xs.length = 2^n) (w : Stream n s) {j : ℕ}
    (done : (report n s xs j w).1 ≠ none) (k : ℕ) (p : j ≤ k) :
    report n s xs k w = report n s xs j w := by
  induction k, p using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    have hk : (report n s xs k w).1 ≠ none := by rw [ih]; exact done
    apply Eq.trans _ ih
    simp only [report,same n s xs h] at hk ⊢
    rw [List.ofFn_succ',List.concat_eq_append]
    exact stable _ _ _ _ _ _ hk

theorem growing (h : xs.length = 2^n) :
    Monotone (fun j w => (report n s xs j w).2) := by
  apply monotone_nat_of_le_succ
  intro j w
  simp only [report,same n s xs h]
  rw [List.ofFn_succ',List.concat_eq_append]
  exact longer _ _ _ _ _ _

-- For almost every infinite tape the final answer and the cost stabilize
-- together, and the supremum of truncated costs is the realized cost.
theorem terminates (h : xs.length = 2^n) :
    ∀ᵐ w ∂law (size n s), ∃ (j : ℕ) (a : Result n s) (k : ℕ), a ≠ none ∧ correct n s (fun i => xs.getD i false) a ∧
      total n s xs w = k ∧ ∀ i ≥ j, report n s xs i w = (a,k) := by
  filter_upwards [stops n s xs h] with w hw
  obtain ⟨j,hj⟩ := hw
  refine ⟨j,_,_,hj,?_,?_,fun i hi => stableAfter n s xs h w hj i hi⟩
  · rw [report,same n s xs h]
    exact randCorrect _ _ _ _
  apply le_antisymm _ (le_iSup (fun i => ((report n s xs i w).2 : ℝ≥0∞)) j)
  apply iSup_le
  intro i
  rcases le_total i j with e|e
  · exact Nat.cast_le.mpr (growing n s xs h e w)
  rw [stableAfter n s xs h w hj i e]

theorem expectedCalls (h : xs.length = 2^n) :
    ∃ m : ℝ, (∫⁻ w, total n s xs w ∂law (size n s)) = ENNReal.ofReal m ∧
      3*m ≤ (2*(size n s:ℝ)+3)*(32*(3*(size n s:ℝ)+1))+3 := by
  obtain ⟨m,e,b⟩ := (lasVegas n s xs h).2
  exact ⟨m,converge (fun _ u => (outcome n s xs (List.ofFn u)).2) (growing n s xs h) e,b⟩

variable {L : ℕ}

theorem usedMore (f : Vec L → Table) (t : Table) (N : ℕ) (V : Space L) (rs : List (Seed L))
    (r : Seed L) : used f t N V rs ≤ used f t N V (rs ++ [r]) := by
  induction rs generalizing V with
  | nil => exact Nat.zero_le _
  | cons a rs ih =>
    rw [List.cons_append,used,used]
    split
    · exact Nat.add_le_add_left (ih _) _
    · exact le_rfl

def attempts (t : Table) (w : Stream n s) : ℝ≥0∞ :=
  ⨆ j, (used (table n s) t (2^n) (initial n s) (List.ofFn (IID.take j w)) : ℝ≥0∞)

theorem expectedAttempts (t : Table) :
    ∃ m : ℝ, (∫⁻ w, attempts n s t w ∂law (size n s)) = ENNReal.ofReal m ∧
      m ≤ 32*(3*(size n s:ℝ)+1)/3 := by
  obtain ⟨m,e,b⟩ := meanLimit (table n s) t (2^n) (initial n s)
  refine ⟨m,converge (fun _ u => used (table n s) t (2^n) (initial n s) (List.ofFn u)) ?_ ?_,b⟩
  · apply monotone_nat_of_le_succ
    intro j w
    dsimp only
    rw [List.ofFn_succ',List.concat_eq_append]
    exact usedMore _ _ _ _ _ _
  · simp only [actualCost]
    exact e

-- One additional seed is consumed precisely on a still unfinished prefix.
theorem increment (f : Vec L → Table) (t : Table) (N : ℕ) (V : Space L) (rs : List (Seed L))
    (r : Seed L) :
    used f t N V (rs ++ [r]) = used f t N V rs + late f t N V rs := by
  induction rs generalizing V with
  | nil => by_cases hv : V.Nonempty <;> simp [used,late,drive,hv]
  | cons a rs ih =>
    by_cases hv : V.Nonempty
    · rw [List.cons_append,used,used,if_pos hv,if_pos hv,lateStep _ _ _ _ hv,ih,add_assoc]
    simp [used,late,drive,hv]

theorem prefixAttempts (h : xs.length = 2^n) (j : ℕ) (w : Stream n s) :
    used (table n s) (fun i => xs.getD i false) (2^n) (initial n s) (List.ofFn (IID.take j w)) =
    ∑ i ∈ Finset.range j, if (report n s xs i w).1 = none then 1 else 0 := by
  induction j with
  | zero => simp [used]
  | succ j ih =>
    rw [Finset.sum_range_succ,List.ofFn_succ',List.concat_eq_append,increment,← ih]
    simp only [report,same n s xs h,randRefines,late]
    rfl

theorem deadline (h : xs.length = 2^n) :
    law (size n s) {w | (report n s xs (32*(3*size n s+1)) w).1 = none} ≤
      ENNReal.ofReal (1/3) := by
  let j := 32*(3*size n s+1)
  rw [timeoutLaw]
  apply ENNReal.ofReal_le_ofReal
  unfold tail
  rw [div_le_div_iff₀ (posTapes _) (by norm_num),one_mul,mul_comm]
  have a := capped n s xs h
  simp only [Fintype.card_fun,Fintype.card_fin] at a
  exact_mod_cast a

end
end Median.Infinite
