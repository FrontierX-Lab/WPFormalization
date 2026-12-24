import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalInteriorIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.RawReindex

/-! At the actual red-incoming quarter-scale argument the inverse partition
function lies strictly inside the positive branch. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.CoefficientRoot

open WP WP.Analysis VertexRoot

private theorem sqrt_y0_quarter : Real.sqrt (y₀ / 4) = firstJ₀Zero / 4 := by
  rw [y₀_eq_firstJ0Zero, show firstJ₀Zero ^ 2 / 4 / 4 = (firstJ₀Zero / 4) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg firstJ0Zero_pos.le (by norm_num))]

private theorem XR_quarter_eq_critical_half : XR (y₀ / 4) = Real.pi ^ 2 * (ordinaryQ / 4) := by
  have h : XR (y₀ / 4) = (firstJ₀Zero / 4) * J1 (firstJ₀Zero / 2) := by
    rw [XR, X_eq_sqrt_besselJ1,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (div_nonneg y₀_pos.le (by norm_num))),
      Complex.ofReal_re, sqrt_y0_quarter]
    rw [show 2 * ((firstJ₀Zero / 4 : ℝ) : ℂ) = ((firstJ₀Zero / 2 : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, J1]
  rw [h, ordinaryQ, Fcrit, ite_eq_right (half_pos Real.pi_pos).ne']
  rw [show firstJ₀Zero * (Real.pi / 2) / Real.pi = firstJ₀Zero / 2 by field_simp]
  field_simp

private theorem a_quarter_eq_half_bessel : a (y₀ / 4) = J0 (firstJ₀Zero / 2) := by
  have h := congrArg Complex.re (derivX_ofReal (y₀ / 4))
  rw [derivX_eq_besselJ0,
    Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (div_nonneg y₀_pos.le (by norm_num))),
    Complex.ofReal_re, sqrt_y0_quarter] at h
  rw [show 2 * ((firstJ₀Zero / 4 : ℝ) : ℂ) = ((firstJ₀Zero / 2 : ℝ) : ℂ) by push_cast; ring] at h
  exact h.symm

/-- The radius at the red-incoming half-angle scaling is strictly below
the same original critical coordinate used by the tree coefficients. -/
theorem ordinaryQ_quarter_mem_subcritical : ordinaryQ / 4 ∈ Ioo 0 xiCrit := by
  refine ⟨div_pos P0AuthorRebase.ordinaryQ_pos (by norm_num), ?_⟩
  have hx := XR_strictMonoOn (mem_Iic.mpr (show y₀ / 4 ≤ y₀ by linarith [y₀_pos]))
    (mem_Iic.mpr le_rfl) (show y₀ / 4 < y₀ by linarith [y₀_pos])
  change XR (y₀ / 4) < xCritical at hx
  rw [XR_quarter_eq_critical_half] at hx
  have hS : Real.pi ^ 2 * xiCrit = xCritical := by
    rw [← criticalXi_eq_native, WP.V5.BC.criticalXi]
    field_simp
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos Real.pi_pos)).mp
  rwa [hS]

/-- The actual angle-zero partition function's inverse at the original
red-incoming argument is the quarter-scaled critical Bessel parameter. -/
theorem scaledRealInverse_ordinaryQ_quarter :
    scaledRealInverse (ordinaryQ / 4) = WP.V5.BC.criticalZ / 4 := by
  unfold scaledRealInverse
  rw [← XR_quarter_eq_critical_half,
    inverseY_eq_of_root _ _ (by linarith [y₀_pos]) rfl, WP.V5.BC.criticalZ]
  ring

/-- The derivative at the original red-incoming argument is the
reciprocal original half-angle Bessel value. -/
theorem scaledRealInverse_hasDerivAt_ordinaryQ_quarter :
    HasDerivAt scaledRealInverse (J0 (firstJ₀Zero / 2))⁻¹ (ordinaryQ / 4) := by
  have hInv := (inverseY_analytic_hasDerivAt_of_lt (y₀ / 4)
    (by linarith [y₀_pos])).2
  rw [XR_quarter_eq_critical_half, a_quarter_eq_half_bessel] at hInv
  have hMul := (hasDerivAt_id (ordinaryQ / 4)).const_mul (Real.pi ^ 2)
  have h := (hInv.comp (ordinaryQ / 4) hMul).div_const (Real.pi ^ 2)
  convert h using 1
  · rfl
  · simp only [mul_one]
    field_simp

end WP.V5.Brownian.BC.CoefficientRoot
