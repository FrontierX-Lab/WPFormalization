import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiCover

/-! Lifting the motion through any unramified target chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


variable {G L φ H : ℂ → ℂ} {D : Set ℂ} {z t : ℂ}

theorem lift_germ (hD : IsOpen D) (hz : z ∈ D) (hm : MapsTo H D D)
    (hc : ContinuousAt H z) (hl : ∀ w ∈ D, AnalyticAt ℂ L w ∧ deriv L w ≠ 0)
    (he : ∀ w ∈ D, L (H w) = shift G φ t w) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B (shift G φ t z) ∧ H =ᶠ[𝓝 z] B ∘ shift G φ t := by
  obtain ⟨ha, hn⟩ := hl _ (hm hz)
  rw [← he z hz]
  refine ⟨_, ha.analyticAt_localInverse hn, ?_⟩
  filter_upwards [hD.eventually_mem hz,
    hc.eventually (ha.hasStrictDerivAt.eventually_left_inverse hn)] with w hw hw'
  rw [Function.comp_apply, ← he w hw, hw']

theorem homeo_at {U : ↥D ≃ₜ ↥D}
    (hu : ∀ w : ↥D, H w = (U w).val) :
    MapsTo H D D ∧ ContinuousOn H D ∧ InjOn H D := by
  refine ⟨fun w hw => ?_, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · exact (hu ⟨w, hw⟩).symm ▸ (U ⟨w, hw⟩).property
  · have h : D.domRestrict H = fun w => ↑(U w) := funext hu
    rw [h]
    exact continuous_subtype_val.comp U.continuous
  · intro w hw v hv e
    have h : U ⟨w, hw⟩ = U ⟨v, hv⟩ := Subtype.ext
      ((hu ⟨w, hw⟩).symm.trans (e.trans (hu ⟨v, hv⟩)))
    exact congrArg Subtype.val (U.injective h)

end WP.Analysis.PlanarRegularity.Beltrami
