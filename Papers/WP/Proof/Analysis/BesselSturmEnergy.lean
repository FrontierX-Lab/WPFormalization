import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# A complex Sturm energy identity on the unit interval

For `(t u')' = -w u`, a vanishing boundary product at one and a nonzero value at zero
force the spectral parameter to be real and nonnegative. The proof uses the
actual complex-valued energy identity and strictly positive mass integral.
-/

noncomputable section
namespace WP.Analysis
open Complex Set MeasureTheory

/-- Integration by parts for the singular Sturm equation, with the boundary
term at zero vanishing because of its factor `t`. -/
theorem bessel_sturm_energy_identity_of_boundary (u v : ℝ → ℂ) (w : ℂ)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (v t) t)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1))
    (hode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * v t) (-w * u t) t)
    (hBoundary : v 1 * star (u 1) = 0) :
    w * Complex.ofReal (∫ t : ℝ in 0..1, Complex.normSq (u t)) =
      Complex.ofReal (∫ t : ℝ in 0..1, t * Complex.normSq (v t)) := by
  have huc : ContinuousOn u (Icc (0 : ℝ) 1) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hA : ContinuousOn (fun t => Complex.normSq (u t)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_normSq.comp_continuousOn huc
  have hB : ContinuousOn (fun t => t * Complex.normSq (v t)) (Icc (0 : ℝ) 1) :=
    continuousOn_id.mul (Complex.continuous_normSq.comp_continuousOn hv)
  have hAc : ContinuousOn (fun t => (Complex.normSq (u t) : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hA
  have hBc : ContinuousOn (fun t => ((t * Complex.normSq (v t) : ℝ) : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hB
  have hiA : IntervalIntegrable (fun t => w * (Complex.normSq (u t) : ℂ)) volume 0 1 :=
    (hAc.const_mul w).intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hiB : IntervalIntegrable (fun t => ((t * Complex.normSq (v t) : ℝ) : ℂ)) volume 0 1 :=
    hBc.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => ((t : ℂ) * v t) * star (u t))
        (((t * Complex.normSq (v t) : ℝ) : ℂ) - w * (Complex.normSq (u t) : ℂ)) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    convert (hode t ht').mul (hu t ht').star using 1
    rw [Complex.ofReal_mul, ← Complex.mul_conj, ← Complex.mul_conj]
    change (t : ℂ) * (v t * star (v t)) - w * (u t * star (u t)) = _
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hiB.sub hiA)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    hBoundary, sub_self] at he
  rw [intervalIntegral.integral_sub hiB hiA, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at he
  exact (sub_eq_zero.mp he).symm

/-- The boundary identity for an endpoint with a Dirichlet condition. -/
theorem bessel_sturm_energy_identity (u v : ℝ → ℂ) (w : ℂ)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (v t) t)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1))
    (hode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * v t) (-w * u t) t)
    (hu1 : u 1 = 0) :
    w * Complex.ofReal (∫ t : ℝ in 0..1, Complex.normSq (u t)) =
      Complex.ofReal (∫ t : ℝ in 0..1, t * Complex.normSq (v t)) :=
  bessel_sturm_energy_identity_of_boundary u v w hu hv hode (by simp [hu1])

/-- The mass integral is strictly positive even though the normalization is at
an endpoint: continuity and nonnegativity propagate it to positive measure. -/
theorem bessel_sturm_mass_pos (u v : ℝ → ℂ)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (v t) t)
    (hu0 : u 0 = 1) :
    0 < ∫ t : ℝ in 0..1, Complex.normSq (u t) := by
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
  · exact Complex.continuous_normSq.comp_continuousOn
      (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
  · intro t _
    exact Complex.normSq_nonneg _
  · refine ⟨0, by simp, ?_⟩
    simp [hu0]

/-- Reality and nonnegativity of the spectral parameter in the singular Sturm
problem, under ordinary differentiability and continuity hypotheses. -/
theorem bessel_sturm_parameter_real_nonneg_of_boundary (u v : ℝ → ℂ) (w : ℂ)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (v t) t)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1))
    (hode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * v t) (-w * u t) t)
    (hu0 : u 0 = 1) (hBoundary : v 1 * star (u 1) = 0) : w.im = 0 ∧ 0 ≤ w.re := by
  have he := bessel_sturm_energy_identity_of_boundary u v w hu hv hode hBoundary
  have hA := bessel_sturm_mass_pos u v hu hu0
  have hB : 0 ≤ ∫ t : ℝ in 0..1, t * Complex.normSq (v t) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht =>
      mul_nonneg ht.1 (Complex.normSq_nonneg _))
  have him := congrArg Complex.im he
  have hre := congrArg Complex.re he
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, sub_zero] at him hre
  constructor
  · exact (mul_eq_zero.mp him).resolve_right (ne_of_gt hA)
  · exact nonneg_of_mul_nonneg_left (hre.symm ▸ hB) hA

/-- Reality and nonnegativity for the endpoint Dirichlet problem. -/
theorem bessel_sturm_parameter_real_nonneg (u v : ℝ → ℂ) (w : ℂ)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (v t) t)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1))
    (hode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * v t) (-w * u t) t)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) : w.im = 0 ∧ 0 ≤ w.re :=
  bessel_sturm_parameter_real_nonneg_of_boundary u v w hu hv hode hu0 (by simp [hu1])

end WP.Analysis
