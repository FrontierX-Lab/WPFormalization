import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedModelMatrix
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedModelEntries

/-! A polynomial estimate for the moving half-frame in the actual cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped UpperHalfPlane MatrixGroups Matrix.Norms.Elementwise
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Reflection

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

theorem model_growth (P : SL₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 ≤ z.im → ∀ (θ : ℝ) (X : Mat),
      ‖mirror (act (proj (halfFrame (↑(P • z) : ℂ) θ)) X)‖ ≤
        C * (1 + ‖(z : ℂ)‖) ^ 2 * ‖X‖ := by
  refine ⟨16 * ‖P.val‖ ^ 2 + 1,by positivity,?_⟩
  intro z hz θ X
  have h : ‖(halfFrame (↑(P • z) : ℂ) θ).val‖ ≤
      2 * (‖P.val‖ * (1 + ‖(z : ℂ)‖)) := by
    rw [halfFrame_matrix θ (P • z).im_pos,model]
    refine (product_estimate _ _).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (triangular_estimate P z hz) zero_le_two)
      (turn_estimate θ) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  refine (reflected_estimate _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (le_of_lt (lt_add_one _)) (sq_nonneg _))

end Physical.Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
