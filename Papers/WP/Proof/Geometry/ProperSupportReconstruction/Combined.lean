import Papers.WP.Proof.Geometry.ProperSupportReconstruction.GPMetric
import Papers.WP.Proof.Geometry.ProperMeasuredGluing.GHPMetric

/-! Complete original proper measured geometry telescopes. All actual objects,
normal source premises, zero measures and off-support roots are unchanged. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.MeasuredGeometry.ProperGPSupport

 theorem proper_local_zero_iff_proved (X Y : ProperPointedMeasured) :
    (localGHP X Y = 0 ↔ RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    (localGP X Y = 0 ↔ RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) :=
  ⟨ProperGluing.localGHP_zero_iff_measured_isometry X Y, localGP_zero_iff_support_isometry X Y⟩

 theorem proper_isometry_of_ae_balls_proved (X Y : ProperPointedMeasured) :
    ((∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), RootedMeasuredIsometry
      (closedBallSpace X.toPointedMeasured r.toNNReal)
      (closedBallSpace Y.toPointedMeasured r.toNNReal)) →
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    ((∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), RootedSupportIsometry
      (closedBallSpace X.toPointedMeasured r.toNNReal)
      (closedBallSpace Y.toPointedMeasured r.toNNReal)) →
      RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) :=
  ⟨ProperGluing.measured_isometry_of_ae_balls X Y, support_isometry_of_ae_balls X Y⟩

 theorem proper_quotient_bridges_proved (X Y : ProperPointedMeasured) :
    (toProperGHP X = toProperGHP Y ↔
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    (toProperGP X = toProperGP Y ↔
      RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    localGHPDistance (toProperGHP X) (toProperGHP Y) = localGHP X Y ∧
    localGPDistance (toProperGP X) (toProperGP Y) = localGP X Y :=
  ⟨(ProperZero.proper_quotient_relation_bridges X Y).1,
    (ProperZero.proper_quotient_relation_bridges X Y).2,
    ProperZero.properGHP_representative_inf_eq X Y, properGP_representative_inf_eq X Y⟩

end WP.V5.MeasuredGeometry.ProperGPSupport
