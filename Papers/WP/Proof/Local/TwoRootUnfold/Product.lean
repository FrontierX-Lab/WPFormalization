import Papers.WP.Proof.Local.TwoRootUnfold.Measures
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Function
open scoped ENNReal Pointwise
namespace WP.V5.Stage1.TwoRootUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.CosetUnfolding

/-- BOTH physical roots unfold independently into the SAME literal subgroup
frame quotient. The exact product has two coset indices, no index factor
and no extra coarea/rotation normalization. Infinite coarea is allowed. -/
theorem actual_two_root_quotient_frame_coset_unfolding
    (FH : FixedFrameHaarGeometry) (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (F : FrameBundle (subgroupSurface Gamma H) × FrameBundle (subgroupSurface Gamma H) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x in frameFundamentalSet Gamma, ∫⁻ y in frameFundamentalSet Gamma,
      ∑' q : Deck Gamma ⧸ H, ∑' r : Deck Gamma ⧸ H,
        F (frameProjection (subgroupSurface Gamma H) ((q.out : PSL2)⁻¹*x),
          frameProjection (subgroupSurface Gamma H) ((r.out : PSL2)⁻¹*y)) ∂modelFrameHaar ∂modelFrameHaar) =
      ∫⁻ fr, ∫⁻ fr', F (fr,fr')
        ∂frameMeasure (subgroupSurface Gamma H) ∂frameMeasure (subgroupSurface Gamma H) := by
  let : DiscreteTopology (Deck Gamma) := Gamma.property.1
  let : Countable (Deck Gamma) := inferInstance
  let : Countable (Deck Gamma ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  let := actual_frame_measure_sFinite (subgroupSurface Gamma H)
  have hpr (r : Deck Gamma ⧸ H) : Measurable (fun y : PSL2 =>
      frameProjection (subgroupSurface Gamma H) ((r.out : PSL2)⁻¹*y)) :=
    (continuous_frameProjection (subgroupSurface Gamma H)).measurable.comp
      (continuous_const.mul continuous_id).measurable
  have hInner (x : PSL2) :
      (∫⁻ y in frameFundamentalSet Gamma,
        ∑' q : Deck Gamma ⧸ H, ∑' r : Deck Gamma ⧸ H,
          F (frameProjection (subgroupSurface Gamma H) ((q.out : PSL2)⁻¹*x),
            frameProjection (subgroupSurface Gamma H) ((r.out : PSL2)⁻¹*y)) ∂modelFrameHaar) =
        ∑' q : Deck Gamma ⧸ H, ∫⁻ fr',
          F (frameProjection (subgroupSurface Gamma H) ((q.out : PSL2)⁻¹*x),fr')
            ∂frameMeasure (subgroupSurface Gamma H) := by
    rw [lintegral_tsum (μ := modelFrameHaar.restrict (frameFundamentalSet Gamma))
      (f := fun (q : Deck Gamma ⧸ H) (y : PSL2) => ∑' r : Deck Gamma ⧸ H,
        F (frameProjection (subgroupSurface Gamma H) ((q.out : PSL2)⁻¹*x),
          frameProjection (subgroupSurface Gamma H) ((r.out : PSL2)⁻¹*y)))
      (fun q => (Measurable.tsum (fun r =>
        hF.comp (measurable_const.prodMk (hpr r)))).aemeasurable)]
    apply tsum_congr
    intro q
    exact actual_quotient_frame_coset_unfolding FH Gamma H _
      (hF.comp measurable_prodMk_left)
  simp_rw [hInner]
  exact actual_quotient_frame_coset_unfolding FH Gamma H _ hF.lintegral_prod_right'

end WP.V5.Stage1.TwoRootUnfold
