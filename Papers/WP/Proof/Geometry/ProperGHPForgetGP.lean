import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor
import Papers.WP.Proof.Geometry.ProperSupportReconstruction.Combined

/-! Forget the Hausdorff term while keeping the original root, closed
ambient ball distances, and unnormalized restricted measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Metric MeasureTheory
open scoped NNReal

namespace WP.V5.MeasuredGeometry

open CompactProper CompactGlobal

/-- Omitting the Hausdorff term decreases the original weighted local cost. -/
theorem localGP_le_localGHP (X Y : ProperPointedMeasured) : localGP X Y ≤ localGHP X Y := by
  unfold localGP localGHP
  apply integral_mono_ae (ProperCosts.ball_gp_integrable X Y) (ProperCosts.ball_ghp_integrable X Y)
  exact ae_of_all _ (fun r => mul_le_mul_of_nonneg_left
    (min_le_min le_rfl
      (CompactMeasuredComparison.compactGP_le_compactGHP (X.closedBall r.toNNReal) (Y.closedBall r.toNNReal)))
    (Real.exp_nonneg _))

/-- The metric inducing the already defined local GP topology. -/
@[instance_reducible] def properGPClassMetric : MetricSpace ProperGP :=
  let h := ProperGPSupport.localGP_metric_axioms_proved
  let hs : ∀ x, localGPDistance x x = 0 := fun x => (h.2.2.2 x x).mpr rfl
  let hz : ∀ x y, localGPDistance x y = 0 → x = y := fun x y => (h.2.2.2 x y).mp
  @MetricSpace.replaceTopology ProperGP inferInstance
    (distanceMetric localGPDistance hs h.2.1 h.2.2.1 hz)
    (distanceMetric_topology localGPDistance hs h.2.1 h.2.2.1 hz)

/-- The original proper GHP class determines the original proper GP class
with the same physical root, including a root outside the area support. -/
def properGHPToGP : ProperGHP → ProperGP :=
  Quot.lift toProperGP (fun X Y h => by
    have hGHP : localGHP X Y = 0 := (ProperGluing.localGHP_zero_iff_measured_isometry X Y).mpr h
    have hGP : localGP X Y = 0 :=
      le_antisymm ((localGP_le_localGHP X Y).trans_eq hGHP) (ProperZero.localGP_nonneg X Y)
    exact (ProperZero.proper_quotient_relation_bridges X Y).2.mpr
      ((ProperGPSupport.localGP_zero_iff_support_isometry X Y).mp hGP))

theorem properGHPToGP_mk (X : ProperPointedMeasured) :
    properGHPToGP (toProperGHP X) = toProperGP X := rfl

theorem lipschitz_properGHPToGP :
    let _ : MetricSpace ProperGHP := properClassMetric
    let _ : MetricSpace ProperGP := properGPClassMetric
    LipschitzWith 1 properGHPToGP := by
  intro _ _
  apply LipschitzWith.of_dist_le_mul
  intro q q'
  refine Quot.inductionOn q ?_
  intro X
  refine Quot.inductionOn q' ?_
  intro Y
  change localGPDistance (toProperGP X) (toProperGP Y) ≤
    (1 : ℝ) * localGHPDistance (toProperGHP X) (toProperGHP Y)
  rw [one_mul]
  exact (ProperGPSupport.properGP_representative_inf_eq X Y).trans_le
    ((localGP_le_localGHP X Y).trans_eq (ProperZero.properGHP_representative_inf_eq X Y).symm)

theorem continuous_properGHPToGP : Continuous properGHPToGP := by
  let _ : MetricSpace ProperGHP := properClassMetric
  let _ : MetricSpace ProperGP := properGPClassMetric
  exact lipschitz_properGHPToGP.continuous

end WP.V5.MeasuredGeometry
