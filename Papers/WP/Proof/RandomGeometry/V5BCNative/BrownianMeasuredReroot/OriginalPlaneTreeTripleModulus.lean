import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeHeadModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceTightness
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallDyadic

/-! Transfer Hölder regularity to the actual second coordinate in every
subsequential weak limit. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark

private abbrev P := C(I, ℝ)

theorem ae_finiteSnake_holder {p β : ℝ≥0} (hb : 0 < β) (hp : 2 * β < p) (hp' : 2 * p < 1) :
    ∀ᵐ x ∂normalizedFiniteSnakeLaw.toMeasure,
      ∃ K : ℝ≥0, HolderOnWith K β x.2 (Icc 0 1) := by
  let κ := finiteSnakeLabelKernelOnPaths (zero_le_one : (0 : ℝ) ≤ 1)
  change ∀ᵐ x ∂normalizedExcursionRadialBridgeLaw.toMeasure ⊗ₘ κ,
    ∃ K : ℝ≥0, HolderOnWith K β x.2 (Icc 0 1)
  apply Measure.ae_compProd_of_ae_ae ((measurable_unit_holder β).preimage measurable_snd)
  filter_upwards [ae_holder_normalizedExcursionRadialBridgeLaw,
    excursion_holder (lt_trans (by positivity) hp) hp'] with e he he'
  obtain ⟨C, hC⟩ := he'
  let E : FiniteSnakeHolderLifetime 1 := ⟨e, he⟩
  change ∀ᵐ z : C(ℝ, ℝ) ∂finiteSnakeLabelKernelOnPaths zero_le_one E.val,
    ∃ K : ℝ≥0, HolderOnWith K β z (Icc 0 1)
  rw [finiteSnakeLabelKernelOnPaths_apply_of_valid]
  exact ae_kernel_holder E hC hb hp

abbrev head (z : P) := extendDurationPath (zero_le_one : (0 : ℝ) ≤ 1) z

theorem ae_triple_holder {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}
    (hφ : Tendsto φ atTop atTop) (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {β : ℝ≥0} (hb : 0 < β) (hb' : 4 * β < 1) :
    ∀ᵐ w ∂μ.toMeasure, ∃ K : ℝ≥0, HolderOnWith K β (head w.1.2) (Icc 0 1) := by
  let p := β + 1 / 4
  have hp : 2 * β < p := by unfold p; linarith
  have hp' : 2 * p < 1 := by unfold p; linarith
  let S := {z : P × P | ∃ K : ℝ≥0, HolderOnWith K β (head z.2) (Icc 0 1)}
  have hs : MeasurableSet S := (measurable_unit_holder β).preimage
    ((measurable_extendDurationPath zero_le_one).comp measurable_snd)
  have he : ∀ᵐ z ∂unitSnakePairLaw.toMeasure, z ∈ S := by
    rw [unitSnakePairLaw, ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff continuous_unitSnakePair.measurable.aemeasurable hs).mpr
    filter_upwards [ae_finiteSnake_holder hb hp hp'] with x hx
    obtain ⟨K, hK⟩ := hx
    have hval (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        head (unitSnakePair x).2 s = x.2 s := by
      change x.2 (projIcc 0 1 zero_le_one s) = _
      rw [coe_projIcc, min_eq_right hs.2, max_eq_right hs.1]
    refine ⟨K, ?_⟩
    intro s hs t ht
    rw [hval _ hs, hval _ ht]
    exact hK.edist_le hs ht
  rw [← triple_limit_pair hφ hμ, ProbabilityMeasure.toMeasure_map] at he
  exact (ae_map_iff measurable_fst.aemeasurable hs).mp he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
