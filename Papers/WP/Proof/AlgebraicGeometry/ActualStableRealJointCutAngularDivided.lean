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


theorem crossed_step (Q B T : Alt d 2) (j : ℕ) :
    W (2 * j + 1 + 1) 2 (crossed Q B T j) (B - Q) =
      W (2 * (j + 1)) 2 (power B (j + 1)) T -
        W (2 * (j + 1)) 2 (power Q (j + 1)) T := by
  induction j with
  | zero =>
    rw [crossed,wedge_exchange (power Q 0) T (B - Q)]
    simp only [power,_root_.map_sub,_root_.sub_apply]
  | succ j ih =>
    have h₁ : W (2 * (j + 1) + 1 + 1) 2
        (W (2 * j + 1 + 1) 2 (crossed Q B T j) B) (B - Q) =
        W (2 * (j + 1) + 1 + 1) 2 (W (2 * j + 1 + 1) 2 (crossed Q B T j) (B - Q)) B :=
      wedge_exchange _ _ _
    have h₂ : W (2 * (j + 1) + 1 + 1) 2
        (W (2 * (j + 1)) 2 (power Q (j + 1)) T) (B - Q) =
        W (2 * (j + 1) + 1 + 1) 2 (W (2 * (j + 1)) 2 (power Q (j + 1)) (B - Q)) T :=
      wedge_exchange _ _ _
    have h₃ (U : Alt d 2) : W (2 * (j + 1) + 1 + 1) 2
        (W (2 * (j + 1)) 2 (power U (j + 1)) T) B =
        W (2 * (j + 1) + 1 + 1) 2 (W (2 * (j + 1)) 2 (power U (j + 1)) B) T :=
      wedge_exchange _ _ _
    rw [crossed,_root_.map_add,_root_.add_apply,h₁,h₂,ih,_root_.map_sub,
      _root_.sub_apply,h₃,h₃]
    simp only [_root_.map_sub,_root_.sub_apply,power]
    abel

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
