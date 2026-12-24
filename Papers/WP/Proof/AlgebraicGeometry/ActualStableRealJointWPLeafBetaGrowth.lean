import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleTrace

/-! Elementwise control of the real Beltrami matrix by its scalar coefficient. -/

noncomputable section
set_option autoImplicit false

open scoped Matrix.Norms.Elementwise ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

theorem beta_growth (s : ℝ) (a w : ℂ) :
    ‖beta s a w‖ ^ 2 ≤ 4 * Real.exp s * Complex.normSq a * ‖w‖ ^ 2 := by
  have h (z : ℂ) : ‖sl z 0‖ ≤ ‖z‖ := by
    apply (Matrix.norm_le_iff (norm_nonneg z)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sl, Real.norm_eq_abs, Complex.abs_re_le_norm, Complex.abs_im_le_norm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h ((scale s : ℂ) * a * conj w)) 2).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, mul_pow, mul_pow,
    Real.norm_eq_abs, sq_abs,
    Complex.normSq_eq_norm_sq, ← scale_sq]
  nlinarith [show 0 ≤ scale s ^ 2 * ‖a‖ ^ 2 * ‖w‖ ^ 2 from by positivity]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
