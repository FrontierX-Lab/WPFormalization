import Papers.WP.Proof.External.Classical.MarkedQuotientBorel
import Papers.WP.Proof.Local.DoublyPointedSurface.BorelPresentation
import Papers.WP.Proof.Local.FullWindowLaws.Uniqueness
import Papers.WP.Proof.Local.InvariantLaw.IRS

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.MarkedQuotientMTP
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.TupleIntegral
open WP.V5.Local.DoubleSurface

/-- The original induced SurfaceGroup sigma faithfully embeds in the actual
closed-subgroup state sigma. This is NOT an inverse of the unframed class law. -/
theorem surfaceIRS_reframe_invariant (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η) :
    ∀ h : PSL2,η.map (fun Γ => reframedSurface Γ h)=η := by
  intro h
  apply WindowLaw.induced_subtype_measure_map_injective IsSurfaceGroup
  change (η.map (fun Γ => reframedSurface Γ h)).map (fun Γ : SurfaceGroup => Γ.val)=
    η.map (fun Γ : SurfaceGroup => Γ.val)
  rw [Measure.map_map measurable_subtype_coe (FrameRight.measurable_fixed_reframe h)]
  have he := hη.2 h
  rw [Measure.map_map (measurable_frameConjugate h) measurable_subtype_coe] at he
  exact he

/-- FULL original two-pointed Borel test domain on the SAME unframed law.
The geometric marked-Borel prerequisite is discharged by the exact approved
ordinary dictionary. All actual root-swap/area/scalar-descent steps are OWN. -/
theorem actual_unframed_law_unimodular (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (hη : IsProbabilityMeasure η)
    (hInv : ∀ h : PSL2,η.map (fun Γ => reframedSurface Γ h)=η) :
    IsUnimodularHyperbolicLaw C (unframedQuotientLaw C η) :=
  original_unframed_law_unimodular_of_marked_borel Classical.actual_joint_marked_class_borel C η hη hInv

/-- Ordinary supported IRS input, original physical area and ALL nonnegative
Borel two-marked classes. Neither finite coarea nor framed-law inversion is used. -/
theorem actual_surfaceIRS_unframed_unimodular (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η) :
    IsUnimodularHyperbolicLaw C (unframedQuotientLaw C η) :=
  actual_unframed_law_unimodular C η hη.1 (surfaceIRS_reframe_invariant η hη)

end WP.V5.Local.MarkedQuotientMTP
