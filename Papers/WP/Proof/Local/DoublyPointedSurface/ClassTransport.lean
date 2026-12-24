import Papers.WP.Proof.Local.DoublyPointedSurface.ClassIntegrals
import Papers.WP.Proof.Local.Targets.OrientationDictionary

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.DoubleSurface
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.QuotientMassTransport

/-- Actual mass transport is now an expectation over the ORIGINAL unframed
law, with genuinely Borel representative-independent class integrals.
The represented two-point test domain is still stated explicitly. -/
theorem original_unframed_law_mass_transport (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (hη : IsProbabilityMeasure η)
    (hInv : ∀ h : PSL2, η.map (fun Γ => reframedSurface Γ h)=η)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m)
    (hB : Measurable (fun p : SurfaceGroup × ℍ => m p.1 (root p.1) (projection p.1 p.2))) :
    (∫⁻ x, classLeftIntegral C m x ∂unframedQuotientLaw C η)=
      ∫⁻ x, classRightIntegral C m x ∂unframedQuotientLaw C η := by
  rw [unframedQuotientLaw,
    lintegral_map (measurable_classLeftIntegral C m hm hB) (measurable_hyperbolicQuotientClass C),
    lintegral_map (measurable_classRightIntegral C m hm hB) (measurable_hyperbolicQuotientClass C)]
  simpa only [classLeftIntegral_source C m hm hB,classRightIntegral_source C m hm hB] using
    actual_quotient_mass_transport C η hη hInv m hm hB

end WP.V5.Local.DoubleSurface
