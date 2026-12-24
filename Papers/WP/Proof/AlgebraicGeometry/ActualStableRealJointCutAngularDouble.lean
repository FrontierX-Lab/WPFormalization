import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularPolarization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakProportionalBasis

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



theorem angular_cross (Q A : Alt d 2) (η : Alt d 1) (q u : E →L[ℝ] ℝ) (j : ℕ) :
    crossed (Q + realModelOneWedge u η) (Q + A + realModelOneWedge u η)
      (realModelOneWedge q η) j = crossed Q (Q + A) (realModelOneWedge q η) j := by
  let β := realModelOneWedge u η
  let T := realModelOneWedge q η
  have hp (n : ℕ) : W (2 * n) 2 (power (Q + β) n) T =
      W (2 * n) 2 (power Q n) T := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change W (2 * n + 2) 2 (W (2 * n) 2 (power (Q + β) n) (Q + β)) T =
        W (2 * n + 2) 2 (W (2 * n) 2 (power Q n) Q) T
      rw [wedge_exchange _ (Q + β) T,wedge_exchange _ Q T,ih,_root_.map_add,
        show T = realModelOneWedge q η from rfl,← linear_right,← linear_left,
        ← linear_left,show W (2 * n + 1) 2 (W (2 * n) 1 (power Q n) η) β = 0 from
          by
            refine (actualRealContinuousWedge_assoc (power Q n) η β).trans ?_
            rw [show W 1 2 η β = 0 from vanish_angular u η,_root_.map_zero]]
      rw [show ∀ n, realModelOneWedge q (0 : Alt d n) = 0 from fun n =>
        ContinuousAlternatingMap.ext fun w => by simp [realModelOneWedge_apply],add_zero]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [crossed,crossed,ih,hp (j+1),_root_.map_add,← linear_crossed,
      ← linear_left,← linear_left,vanish_transgress _ _ _ _ _ (vanish_angular u η)]
    rw [show ∀ n, realModelOneWedge q (0 : Alt d n) = 0 from fun n =>
        ContinuousAlternatingMap.ext fun w => by simp [realModelOneWedge_apply],add_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
