import Papers.WP.Proof.Geometry.ProperSupportReconstruction.SmallMeasure
import Papers.WP.Proof.Geometry.ProperSupportReconstruction.Restriction
import Papers.WP.Proof.Geometry.ProperMeasuredGluing.MeasuredLimit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped NNReal Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGPSupport

/-- Full original root-augmented-support reconstruction from AE actual
restricted-ball isometries. A strictly larger good ball supplies each
smaller WHOLE support-carrier ball, with its actual unscaled comap measure. -/
theorem support_isometry_of_ae_balls (X Y : ProperPointedMeasured)
    (h : ∀ᵐ R : ℝ ∂volume.restrict (Ioi 0), RootedSupportIsometry
      (closedBallSpace X.toPointedMeasured R.toNNReal)
      (closedBallSpace Y.toPointedMeasured R.toNNReal)) :
    RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured := by
  have hz := (ProperZero.localGP_zero_iff_ae_ball_support_isometry X Y).mpr h
  apply (supportCarrier_measured_iff X Y).mp
  apply ProperGluing.measured_isometry_of_cofinal_balls (supportCarrier X) (supportCarrier Y)
  intro n
  obtain ⟨R,hR,hbig⟩ := ProperZero.support_balls_cofinal_of_localGP_zero X Y hz n
  have hbig' : RootedMeasuredIsometry
      (supportCarrier (X.closedBall R).toProper).toPointedMeasured
      (supportCarrier (Y.closedBall R).toProper).toPointedMeasured := hbig
  have hsmall := ProperZero.measured_closedBall hbig' n
  have hxr := smallLarge_measured_isometry X n R hR
  have hyr := smallLarge_measured_isometry Y n R hR
  exact ⟨n,le_refl _, ProperZero.measured_trans hxr
    (ProperZero.measured_trans hsmall (ProperZero.measured_symm hyr))⟩

 theorem localGP_zero_of_support_isometry (X Y : ProperPointedMeasured)
    (h : RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) : localGP X Y = 0 := by
  apply (ProperZero.localGP_zero_iff_ae_ball_support_isometry X Y).mpr
  exact Filter.Eventually.of_forall fun r => support_isometry_closedBall X Y h r.toNNReal

 theorem localGP_zero_iff_support_isometry (X Y : ProperPointedMeasured) :
    localGP X Y = 0 ↔ RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured := by
  constructor
  · intro h
    exact support_isometry_of_ae_balls X Y ((ProperZero.localGP_zero_iff_ae_ball_support_isometry X Y).mp h)
  · exact localGP_zero_of_support_isometry X Y

end WP.V5.MeasuredGeometry.ProperGPSupport
