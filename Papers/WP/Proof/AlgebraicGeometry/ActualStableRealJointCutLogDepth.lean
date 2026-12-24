import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogWeighted
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryCap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftBarrier
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryQuadratic

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



open Poincare Boundary Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {ρ : RealModel d → ℝ}

def depthOf (ρ : E → ℝ) (x : E) := 1 - Real.log (ρ x)

theorem normal_square (h : DifferentiableAt ℝ ρ x) (hz : 0 < ρ x) (u : E) :
    (normal ρ x u)^2 =
      1 / (depthOf ρ x * ceiling (depthOf ρ x))^2 * (dir u (depthOf ρ) x)^2 := by
  have h₁ := ((h.hasFDerivAt.log hz.ne').const_sub 1).fderiv
  unfold dir depthOf normal scale ceiling
  rw [h₁]
  simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul, mul_inv_rev, one_div,
    ← inv_pow]
  ring

theorem slope_unit {t : ℝ} (ht : 1 < t) : capSlope t ∈ Icc (0 : ℝ) 1 := by
  have hc : 1 ≤ ceiling t := le_add_of_nonneg_right (Real.log_nonneg ht.le)
  have hp := one_le_mul_of_one_le_of_one_le ht.le (one_le_pow₀ hc (n := 2))
  exact ⟨inv_nonneg.mpr (zero_le_one.trans hp), inv_le_one_of_one_le₀ hp⟩

theorem height_trace (hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (depthOf ρ) y)
    (h : DifferentiableAt ℝ ρ x) (hz : 0 < ρ x) (ht : 1 < depthOf ρ x) (u : E) :
    planeTrace (cap ∘ depthOf ρ) u (J u) x ≤
      -(normal ρ x u)^2 + capSlope (depthOf ρ x) * planeTrace (depthOf ρ) u (J u) x := by
  rw [normal_square h hz,planeTrace,planeTrace,cap_dir_two hr ht,cap_dir_two hr ht,
    add_add_add_comm,← mul_add,← mul_add]
  refine add_le_add ?_ le_rfl
  rw [← neg_mul,← neg_div]
  exact (mul_le_mul_of_nonneg_right (capSecond_le ht) (by positivity)).trans
    (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (sq_nonneg _))
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
