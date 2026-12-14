import Median.Guarantees
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace Median.IID
open Hash
noncomputable section
variable {L : ℕ}

def law (L : ℕ) : Measure (ℕ → Seed L) :=
  Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (Seed L)).toMeasure

instance (L : ℕ) : IsProbabilityMeasure (law L) := by unfold law; infer_instance

def take (j : ℕ) (w : ℕ → Seed L) : Fin j → Seed L := fun i => w i.val

theorem obs (j : ℕ) : Measurable (take (L := L) j) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)

theorem mass (j : ℕ) (u : Fin j → Seed L) :
    ((law L).map (take j)) {u} = (tapes L j : ℝ≥0∞)⁻¹ := by
  let v : ℕ → Seed L := fun i => if h : i < j then u ⟨i,h⟩ else 0
  have e : take j ⁻¹' ({u} : Set (Fin j → Seed L)) =
      Set.pi (↑(Finset.range j)) (fun i => {v i}) := by
    ext w
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,mem_coe,mem_range]
    constructor
    · intro h i p
      simpa [take,v,p] using congrFun h ⟨i,p⟩
    intro h
    funext i
    simpa [take,v,i.isLt] using h i i.isLt
  rw [Measure.map_apply (obs j) (measurableSet_singleton _),e,law,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,Finset.prod_const,card_range,tapes,Nat.cast_pow,ENNReal.inv_pow]

theorem average (j : ℕ) (f : (Fin j → Seed L) → ℕ) :
    (∫⁻ w, (f (take j w) : ℝ≥0∞) ∂law L) =
    ENNReal.ofReal (((∑ u, f u : ℕ) : ℝ) / tapes L j) := by
  rw [← lintegral_map (measurable_of_finite (fun u => (f u : ℝ≥0∞))) (obs j),
      lintegral_fintype,ENNReal.ofReal_div_of_pos (posTapes j)]
  rw [ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  simp only [mass,Nat.cast_sum,← Finset.sum_mul,div_eq_mul_inv]

theorem prob (j : ℕ) (f : (Fin j → Seed L) → Prop) [DecidablePred f] :
    law L {w | f (take j w)} =
    ENNReal.ofReal (((∑ u, if f u then 1 else 0 : ℕ) : ℝ) / tapes L j) := by
  have h : MeasurableSet {w | f (take j w)} :=
    (obs j) (Set.toFinite {u | f u}).measurableSet
  rw [← lintegral_indicator_one h, ← average j (fun u => if f u then 1 else 0)]
  apply lintegral_congr
  intro w
  by_cases b : f (take j w) <;> simp [Set.indicator,b]

theorem converge (f : ∀ j, (Fin j → Seed L) → ℕ)
    (mono : Monotone (fun j w => f j (take j w))) {m : ℝ}
    (lim : Tendsto (fun j => ((∑ u, f j u : ℕ) : ℝ) / tapes L j) atTop (𝓝 m)) :
    (∫⁻ w, ⨆ j, (f j (take j w) : ℝ≥0∞) ∂law L) = ENNReal.ofReal m := by
  let g (j : ℕ) (w : ℕ → Seed L) : ℝ≥0∞ := f j (take j w)
  have a (j) : Measurable (g j) :=
    (measurable_of_finite (fun u => (f j u : ℝ≥0∞))).comp (obs j)
  have b : Monotone g := fun _ _ h w => Nat.cast_le.mpr (mono h w)
  rw [lintegral_iSup a b]
  apply tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ h => lintegral_mono (μ := law L) (b h)))
  have p := ENNReal.tendsto_ofReal lim
  simp only [g,average]
  exact p

end
end Median.IID
