import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.FullPrefixLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Cylinders

/-! The original full prefix likelihood on the uniformly marked conditioned tree
and on the actual infinite strict BC trajectory. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory
open SourceConstruction

/-- The finite prefix law has density (Y.3) on the live part of the actual
infinite prefix. The early-tip mass of the finite law is kept at the cemetery;
the infinite law is supported entirely on live prefixes. -/
theorem original_prefix_likelihood (θ : SpineType) (N h : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure ((fixedSizeMarkedTreeMeasure θ.val N).map (actualPrefixCode h)) ∧
    (fixedSizeMarkedTreeMeasure θ.val N).map (actualPrefixCode h) =
      (((strictLaw θ).map (fun ω => takePrefix h ω.val)).withDensity
        (prefixRNDensity θ.val N h)).map Sum.inr +
        WP.V5.BC.finiteCemeteryMass θ.val N h • Measure.dirac (Sum.inl ()) ∧
    (strictLaw θ).map (fun ω => (Sum.inr (takePrefix h ω.val) : FullPrefixCarrier h)) =
      ((strictLaw θ).map (fun ω => takePrefix h ω.val)).map Sum.inr := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finiteActualPrefixLaw_pushforward]
    exact finiteActualPrefixLaw_probability θ N h hN
  · rw [strictLaw_cylinders θ h]
    exact actual_full_prefix_RN θ N h
  · exact (Measure.map_map measurable_inr (measurable_spinePrefix θ h)).symm

end WP.V5.Brownian.BC.Common.Followup
