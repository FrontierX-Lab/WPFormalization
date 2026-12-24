import Papers.WP.Proof.Local.TupleIntegral.FrameConfiguration
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! The frame measure is literally quotient Haar restricted to the actual
Dirichlet frame set, conditional only on the ordinary fixed-coordinate Haar
and fundamental-domain facts. No freely selectable measure appears. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation

def frameFundamentalSet (Gamma : SurfaceGroup) : Set PSL2 :=
  (fun h : PSL2 => h • UpperHalfPlane.I) ⁻¹' dirichletDomain Gamma

theorem measurableSet_frameFundamentalSet (Gamma : SurfaceGroup) :
    MeasurableSet (frameFundamentalSet Gamma) :=
  (measurable_dirichletDomain Gamma).preimage
    (continuous_id.smul continuous_const).measurable

/-- Both fields are ordinary geometry of FIXED literal formulas. The Haar
formula is the Iwasawa area times dtheta/pi on 0<=theta<pi; the second field
is the ordinary Dirichlet fundamental-domain theorem. No instance is supplied. -/
structure FixedFrameHaarGeometry : Prop where
  haar : Measure.IsHaarMeasure modelFrameHaar
  fundamental : ∀ Gamma : SurfaceGroup,
    IsFundamentalDomain (Deck Gamma) (frameFundamentalSet Gamma) modelFrameHaar

theorem frameMeasure_eq_restricted_modelHaar (Gamma : SurfaceGroup) :
    frameMeasure Gamma =
      (modelFrameHaar.restrict (frameFundamentalSet Gamma)).map (frameProjection Gamma) := by
  let := rotationAngleLaw_isProbability
  have he : modelFrame ⁻¹' frameFundamentalSet Gamma = dirichletDomain Gamma ×ˢ univ := by
    ext p
    change (modelFrame p • UpperHalfPlane.I ∈ dirichletDomain Gamma) ↔
      (p.1 ∈ dirichletDomain Gamma ∧ p.2 ∈ (univ : Set ℝ))
    rw [modelFrame_smul_I]
    simp
  rw [modelFrameHaar, Measure.restrict_map continuous_modelFrame.measurable
    (measurableSet_frameFundamentalSet Gamma), he, ← Measure.restrict_prod_eq_prod_univ,
    Measure.map_map (continuous_frameProjection Gamma).measurable continuous_modelFrame.measurable]
  rfl

end WP.V5.Local.TupleIntegral
