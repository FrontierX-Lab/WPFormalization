import Papers.WP.Proof.Local.CosetUnfolding.ActualFrames

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace WP.V5.Stage1.TwoRootUnfold
open WP.V5.Local WP.V5.Local.Representation

/-- Literal actual area/rotation frame measure is S-finite even when the
complete subgroup quotient has infinite area. No cofinite/probability
normalization or arbitrary measure is introduced. -/
theorem actual_frame_measure_sFinite (Gamma : SurfaceGroup) : SFinite (frameMeasure Gamma) := by
  let := rotationAngleLaw_isProbability
  unfold frameMeasure frameCoordinateMeasure
  infer_instance

end WP.V5.Stage1.TwoRootUnfold
