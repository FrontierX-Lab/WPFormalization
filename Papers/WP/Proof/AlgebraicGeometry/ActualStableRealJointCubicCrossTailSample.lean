import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailSlot
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedPolynomial

/-! A single stationary bound dominates all fixed-background samples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Annuli Boundary
variable {d : ℕ}
local notation "E" => RealModel d

def tailFactor (d n k : ℕ) : ℝ :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ‖fixedWeight n i‖ * ‖stationaryWeight k j‖

theorem tailFactor_nonneg (d n k : ℕ) : 0 ≤ tailFactor d n k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem tail_sample_bound {Q A T : Alt d 2} {β : Alt d 1} {ξ : E →L[ℝ] ℝ}
    {R U w m b : ℝ} (hA : ‖A‖ ≤ R) (hT : ‖T‖ ≤ U) (n k : ℕ)
    (hh : ∀ P : Alt d 2, ‖P‖ ≤ (d : ℝ) * (R + U) →
      ‖w * flux (Q + P) 0 β ξ‖ ≤ m ^ 2 * b) :
    ‖w * fixedBend Q A T β ξ n k‖ ≤ m ^ 2 * (tailFactor d n k * b) := by
  simp only [fixedBend,bendCoeff_stationary,tailFactor,Finset.sum_mul,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hp : ‖node i • A + node j • T‖ ≤ (d : ℝ) * (R + U) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,mul_add]
    exact add_le_add (mul_le_mul (node_limit i) hA (norm_nonneg _) (by positivity))
      (mul_le_mul (node_limit j) hT (norm_nonneg _) (by positivity))
  rw [add_assoc Q,mul_left_comm w,mul_left_comm w,norm_mul,norm_mul (stationaryWeight k j),
    ← mul_assoc,mul_left_comm (m ^ 2)]
  exact mul_le_mul_of_nonneg_left (hh _ hp) (by positivity)

theorem fixed_bend_smul (Q A T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ)
    (c : ℝ) (n k : ℕ) :
    fixedBend Q A T β (c • ξ) n k = c * fixedBend Q A T β ξ n k := by
  simp only [fixedBend,bendCoeff_stationary,flux_smul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
