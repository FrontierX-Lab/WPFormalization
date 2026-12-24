import Papers.WP.Proof.Local.SpatialFactorialInversion.SourceLaws
import Papers.WP.Proof.Local.PrimitiveRecovery.WindowEvents
import Papers.WP.Proof.Local.FactorialGroup.PrimitiveCap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped NNReal
namespace WP.V5.Local.SpatialInversion
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.SurfaceRooting WP.V5.Local.SamplingFamily WP.V5.Local.AreaRootedBalls
open WP.V5.Local.Statements WP.V5.MeasuredGeometry WP.V5.Local.FactorialGroup

theorem surfaceConfigurationLaw_probability (Γ : CofiniteSurfaceGroup) (R : ℝ) :
    IsProbabilityMeasure (surfaceConfigurationLaw Γ R) := by
  rw [←surfaceFrameLaw_primitive_pushforward]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_primitiveConfigurationExact R).aemeasurable).mpr inferInstance

theorem surfaceConfigurationLaw_cap (Γ : CofiniteSurfaceGroup) (N M : ℕ)
    (hM : ∀ G : SurfaceGroup, (primitiveConfigurationExact G (N : ℝ)).atoms.card≤M) :
    ∀ᵐ q ∂surfaceConfigurationLaw Γ (N : ℝ), q.atoms.card≤M := by
  rw [←surfaceFrameLaw_primitive_pushforward]
  exact actual_primitive_law_cap (surfaceFrameLaw Γ) N M hM

/-- The EXACT original WindowTuple test, without imposing distinctness on
all test inputs; ordered factorial measures impose it in the integration. -/
def inversionWindowTest (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ M : ℝ, ∀ b, |F b|≤M)
    (N j : ℕ) : WindowTuple (N : ℝ) j → ℝ :=
  fun a => forwardDifference (primitiveBallObservable C r F hF hb) j a.val

theorem measurable_inversionWindowTest (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ M : ℝ, ∀ b, |F b|≤M) (N j : ℕ) :
    Measurable (inversionWindowTest C r F hF hb N j) :=
  (InversionProof.measurable_forwardDifference (primitiveBallObservable C r F hF hb) j).comp
    measurable_subtype_coe

theorem inversionWindowTest_norm_le (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ M : ℝ, ∀ b, |F b|≤M)
    (N j : ℕ) (a : WindowTuple (N : ℝ) j) :
    ‖inversionWindowTest C r F hF hb N j a‖≤
      (2 : ℝ)^j*uniformNorm (primitiveBallObservable C r F hF hb) := by
  simpa only [inversionWindowTest,Real.norm_eq_abs] using
    Proof.forwardDifference_bound (primitiveBallObservable C r F hF hb) j a.val

/-- Support of the ORIGINAL factorial measure justifies zero-extension of
these literal window tests; no change to the factorial observable is made. -/
theorem forwardDifference_integral_eq_window (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ M : ℝ, ∀ b, |F b|≤M)
    (Γ : CofiniteSurfaceGroup) (N j : ℕ) :
    (∫ a, forwardDifference (primitiveBallObservable C r F hF hb) j a
      ∂expectedFactorialMeasure (surfaceConfigurationLaw Γ (N : ℝ)) j)=
    ∫ a, extendWindowTest (inversionWindowTest C r F hF hb N j) a
      ∂expectedFactorialMeasure (surfaceConfigurationLaw Γ (N : ℝ)) j := by
  have hs : expectedFactorialMeasure (surfaceConfigurationLaw Γ (N : ℝ)) j
      (tupleWindow (N : ℝ) j)ᶜ=0 := by
    rw [←surfaceFrameLaw_primitive_pushforward]
    exact PrimitiveRecovery.actual_expected_factorial_supported_window (surfaceFrameLaw Γ) (N : ℝ) j
  have hae : ∀ᵐ a ∂expectedFactorialMeasure (surfaceConfigurationLaw Γ (N : ℝ)) j,
      a∈tupleWindow (N : ℝ) j := by
    rw [ae_iff]
    exact hs
  apply integral_congr_ae
  filter_upwards [hae] with a ha
  symm
  exact extendWindowTest_apply (inversionWindowTest C r F hF hb N j) ⟨a,ha⟩

end WP.V5.Local.SpatialInversion
