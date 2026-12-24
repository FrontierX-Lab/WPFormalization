import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogVanishing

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



theorem off_layer {n : ℕ} {ρ : E → ℝ} {x : E} (h : DifferentiableAt ℝ ρ x)
    (hx : x ∉ layer ρ n) :
    fderiv ℝ (rise (radius n / 4) ∘ ρ) x = 0 := by
  have hp : 0 < radius n / 4 := div_pos (radius_pos n) (by norm_num)
  rw [rise_lift h]
  rcases le_or_gt (ρ x) (radius n / 4) with hh|hh
  · rw [rise_first hp hh,zero_smul]
  have he : radius n / 2 ≤ ρ x := le_of_not_gt fun ht => hx ⟨hh,ht⟩
  rw [rise_last hp (by linarith : 2 * (radius n / 4) ≤ ρ x),zero_smul]

theorem scaled_estimate {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ B)
    {ρ : E → ℝ} {x : E} (h : DifferentiableAt ℝ ρ x)
    (F : (E →L[ℝ] ℝ) → ℝ) (hF : ∀ r ξ, F (r • ξ) = r * F ξ) (n : ℕ) :
    step n * ‖F (fderiv ℝ (rise (radius n / 4) ∘ ρ) x)‖ ≤
      (layer ρ n).indicator (fun y => 2 * B * ‖F (normal ρ y)‖) x := by
  by_cases hx : x ∈ layer ρ n
  · rw [indicator_of_mem hx,normal_eq h hx,hF,norm_mul,← mul_assoc,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (coefficient_bound hB hx.1 hx.2) (norm_nonneg _)
  have h₀ : F 0 = 0 := by simpa using hF 0 0
  rw [indicator_of_notMem hx,off_layer h hx,h₀,norm_zero,mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
