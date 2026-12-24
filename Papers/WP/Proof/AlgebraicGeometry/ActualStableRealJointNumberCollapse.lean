import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberString

/-! Cancellation at the removable singularity by summing the shifted string operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open WP.External

variable {g : ℕ} (P : WP.PsiTheory) (h : WP.Stable g 0)


theorem even_scale (n : ℕ) :
    ((2*n+1).factorial : ℝ) = (n.factorial : ℝ) * oddFactorial n * 2^n := by
  apply Complex.ofReal_injective
  push_cast
  exact (WP.Analysis.oddFactorial_factorial n).symm

theorem real_jet (n : ℕ) :
    (iteratedDeriv (n+1) WP.X 0).re = (-1 : ℝ)^n / n.factorial := by
  have he : ((-1 : ℂ)^n / n.factorial) =
      Complex.ofReal ((-1 : ℝ)^n / n.factorial) := by push_cast; rfl
  rw [iteratedDeriv_X_succ_zero, he, Complex.ofReal_re]

def valueWeight (n : ℕ) : ℝ := (-(Real.pi ^ 2))^n / (2*n+1).factorial

theorem times_weight {N : ℕ} (i : Fin N) :
    times N i = -(valueWeight (i.val+1) * oddFactorial (i.val+1)) := by
  have ho : (oddFactorial (i.val+1) : ℝ) ≠ 0 := by
    exact_mod_cast oddFactorial_ne_zero _
  rw [times, real_jet (i.val+1), r_zero_parameter, valueWeight, even_scale,
    div_pow, ← neg_one_mul (Real.pi ^ 2), mul_pow]
  field_simp

include h in
theorem collapse :
    (∑ d ∈ Finset.range (WP.dimension g 1 + 1),
      valueWeight d * normalized P g [d] 0) = 0 := by
  let N := WP.dimension g 1
  have hs := zeroRawAmplitude_string_operator P g 0 N N N h le_rfl 1 one_ne_zero (times N)
  rw [one_mul] at hs
  rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range
    (fun i => valueWeight (i+1) * normalized P g [i+1] 0)]
  have hzero : valueWeight 0 = 1 := by norm_num [valueWeight]
  rw [hzero, one_mul, empty_value P h, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : i.val + 1 ≤ N := i.isLt
  rw [ite_eq_left hi, times_weight, insertion_value P h _ hi]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
