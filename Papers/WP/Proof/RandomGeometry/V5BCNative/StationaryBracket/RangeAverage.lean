import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Corrected
import Papers.WP.Proof.Probability.V5BrownianClassicalStatements

/-! OWN range-zero reindexing of the ONE approved existing Birkhoff leaf.
The transfer uses preservation of the measurable convergence event, and does
not assume an unproved endpoint-term/negligibility result. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryBracket

lemma shifted_sum_range {Ω : Type*} (T : Ω → Ω) (Y : Ω → ℝ) (ω : Ω) (m : ℕ) :
    (∑ i ∈ Finset.range m, Y ((T^[i]) (T ω)))=
      ∑ i ∈ Finset.Icc 1 m, Y ((T^[i]) ω) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_Icc_succ_top (by omega),ih,
      Function.iterate_succ_apply]

/-- The exact range-zero scaled average, with no extra invertibility or tail
premise. This is a proved composition of the existing ordinary input. -/
theorem range_scaled_average {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (hT : Ergodic T μ)
    (Y : Ω → ℝ) (hm : Measurable Y) (hY : Integrable Y μ) (t : ℝ) (ht : 0≤t) :
    ∀ᵐ ω ∂μ, Tendsto (fun h : ℕ =>
      (∑ i ∈ Finset.range ⌊(h : ℝ)*t⌋₊, Y ((T^[i]) ω))/(h : ℝ))
        atTop (𝓝 (t*(∫ ω, Y ω ∂μ))) := by
  let F : ℕ → Ω → ℝ := fun h ω =>
    (∑ i ∈ Finset.range ⌊(h : ℝ)*t⌋₊, Y ((T^[i]) ω))/(h : ℝ)
  have hmF (h : ℕ) : Measurable (F h) :=
    (Finset.measurable_fun_sum _ (fun i _ => hm.comp (hT.measurable.iterate i))).div_const _
  have hE : MeasurableSet {ω | Tendsto (fun h => F h ω) atTop (𝓝 (t*∫ ω, Y ω ∂μ))} :=
    measurableSet_tendsto_fun hmF measurable_const
  have h := WP.V5.Brownian.Classical.stationary_ergodic_scaled_average μ T hT Y hY t ht
  have hp : ∀ᵐ ω ∂μ, Tendsto (fun h => F h (T ω)) atTop (𝓝 (t*∫ ω, Y ω ∂μ)) := by
    filter_upwards [h] with ω hω
    simpa only [F,shifted_sum_range] using hω
  have hmapped := (ae_map_iff hT.aemeasurable hE).mpr hp
  rwa [hT.map_eq] at hmapped

end WP.V5.Brownian.BC.StationaryBracket
