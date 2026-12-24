import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularFirstVariation

/-! Localize a single curvature factor in a mixed volume by finite interpolation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem linear_ext (q : E →L[ℝ] ℝ) (F : Alt d k) :
    extDeriv (fun y => q y • F) 0 = realModelOneWedge q F := by
  have h := realModel_extDeriv_fun_smul q (fun _ => F) 0 q.differentiableAt
    (differentiableAt_const F)
  simpa only [q.hasFDerivAt.fderiv,_root_.map_zero,zero_smul,add_zero] using h

theorem linear_left (q : E →L[ℝ] ℝ) (F : Alt d k) (G : Alt d 2) :
    realModelOneWedge q (W k 2 F G) = W (k + 1) 2 (realModelOneWedge q F) G := by
  rw [← linear_ext,← linear_ext]
  have h : (fun y => q y • W k 2 F G) = fun y => W k 2 (q y • F) G := by
    funext y
    rw [map_smul,_root_.smul_apply]
  rw [h,actualReal_extDeriv_continuousWedge (fun y => q y • F) (fun _ => G)
    (q.differentiableAt.smul (differentiableAt_const F)) (differentiableAt_const G)]
  simp only [_root_.map_zero,zero_smul,_root_.zero_apply,smul_zero,add_zero]

theorem linear_right (q : E →L[ℝ] ℝ) (F : Alt d (2 * k)) (G : Alt d 1) :
    realModelOneWedge q (W (2 * k) 1 F G) =
      W (2 * k) 2 F (realModelOneWedge q G) := by
  rw [← linear_ext,← linear_ext]
  have h : (fun y => q y • W (2 * k) 1 F G) = fun y => W (2 * k) 1 F (q y • G) := by
    funext y
    rw [map_smul]
  rw [h,actualReal_extDeriv_continuousWedge (fun _ => F) (fun y => q y • G)
    (differentiableAt_const F) (q.differentiableAt.smul (differentiableAt_const G))]
  simp only [_root_.map_zero,zero_smul,zero_add,Even.neg_one_pow (even_two_mul k),one_smul]

theorem linear_crossed (Q A : Alt d 2) (η : Alt d 1) (q : E →L[ℝ] ℝ) (j : ℕ) :
    realModelOneWedge q (transgress Q A η j) =
      crossed Q (Q + A) (realModelOneWedge q η) j := by
  induction j with
  | zero => exact linear_right _ _ _
  | succ j ih =>
    have he (F G : Alt d (2 * (j + 1) + 1)) :
        realModelOneWedge q (F + G) = realModelOneWedge q F + realModelOneWedge q G := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [realModelOneWedge_apply,ContinuousAlternatingMap.add_apply,smul_add,
        Finset.sum_add_distrib]
    rw [transgress,crossed,he,linear_left,ih,linear_right]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
