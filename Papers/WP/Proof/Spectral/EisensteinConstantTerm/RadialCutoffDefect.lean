import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspWave
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The actual compact cusp defect is pointwise an affine polynomial in the
complex parameter times its original positive height exponential. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter
open scoped Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private def cutoffFactor (T y : ℝ) : ℝ := Real.smoothTransition (y-T)

def incomingCuspDefectConstant (T y : ℝ) : ℂ := -((y^2*deriv (deriv (cutoffFactor T)) y : ℝ) : ℂ)

def incomingCuspDefectLinear (T y : ℝ) : ℂ := -((2*y*deriv (cutoffFactor T) y : ℝ) : ℂ)

private theorem cutoffFactor_smooth (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffFactor T) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem cutoffFactor_derivative_smooth (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (cutoffFactor T)) :=
  contDiff_infty_iff_deriv.mp (cutoffFactor_smooth T) |>.2

private theorem cutoffFactor_second_continuous (T : ℝ) : Continuous (deriv (deriv (cutoffFactor T))) :=
  (contDiff_infty_iff_deriv.mp (cutoffFactor_derivative_smooth T)).2.continuous

theorem incomingCuspDefectConstant_continuous (T : ℝ) : Continuous (incomingCuspDefectConstant T) :=
  (Complex.continuous_ofReal.comp (continuous_id.pow 2 |>.mul (cutoffFactor_second_continuous T))).neg

theorem incomingCuspDefectLinear_continuous (T : ℝ) : Continuous (incomingCuspDefectLinear T) :=
  (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul (cutoffFactor_derivative_smooth T).continuous)).neg

private theorem cutoffFactor_locally_constant_outside_band {T y : ℝ} (hy : y ∉ Icc T (T+1)) :
    ∃ c : ℝ, cutoffFactor T =ᶠ[𝓝 y] (fun _ => c) := by
  by_cases h : y < T
  · refine ⟨0,?_⟩
    filter_upwards [Iio_mem_nhds h] with z hz
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.le)
  · have h' : T+1 < y := lt_of_not_ge fun he => hy ⟨le_of_not_gt h,he⟩
    refine ⟨1,?_⟩
    filter_upwards [Ioi_mem_nhds h'] with z hz
    exact Real.smoothTransition.one_of_one_le (show 1 ≤ z-T by have ht : T+1<z := hz; linarith)

/-- Both radial source coefficients vanish outside the same literal compact
transition interval of the width-one cutoff. -/
theorem incomingCuspDefect_coefficients_zero_outside {T y : ℝ} (hy : y ∉ Icc T (T+1)) :
    incomingCuspDefectConstant T y = 0 ∧ incomingCuspDefectLinear T y = 0 := by
  obtain ⟨c,hc⟩ := cutoffFactor_locally_constant_outside_band hy
  have h₁ : deriv (cutoffFactor T) y = 0 := by rw [hc.deriv_eq,deriv_const]
  have h₂ : deriv (deriv (cutoffFactor T)) y = 0 := by
    have he := hc.iteratedDeriv_eq 2
    rw [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ',iteratedDeriv_one,
      iteratedDeriv_succ',iteratedDeriv_one] at he
    simpa using he
  exact ⟨by simp [incomingCuspDefectConstant,h₂],by simp [incomingCuspDefectLinear,h₁]⟩

def complexLogHeightWave (s : ℂ) (y : ℝ) : ℂ := Complex.exp (s*(Real.log y : ℂ))

private theorem complexLogHeightWave_eq_cpow (s : ℂ) {y : ℝ} (hy : 0 < y) :
    complexLogHeightWave s y = (y : ℂ)^s := by
  rw [complexLogHeightWave,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ←Complex.ofReal_log hy.le,mul_comm]

private theorem hasDerivAt_logHeightWave (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (complexLogHeightWave s) ((s/(y : ℂ))*complexLogHeightWave s y) y := by
  have hLog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((y : ℂ)⁻¹) y := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (Real.hasDerivAt_log hy.ne')
    change HasDerivAt (Complex.ofRealCLM ∘ Real.log) ((y : ℂ)⁻¹) y
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_inv] using h
  have h := (Complex.hasDerivAt_exp (s*(Real.log y : ℂ))).scomp y (hLog.const_mul s)
  change HasDerivAt (Complex.exp ∘ (fun t : ℝ => s*(Real.log t : ℂ))) _ y
  simpa only [complexLogHeightWave,smul_eq_mul,div_eq_mul_inv] using h

private theorem hasDerivAt_exponent_over_height (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => s/(t : ℂ)) (-s/(y : ℂ)^2) y := by
  have hZ := Complex.ofReal_ne_zero.mpr hy.ne'
  have h := (hasDerivAt_inv hZ).scomp y (Complex.ofRealCLM.hasDerivAt (x := y))
  convert h.const_mul s using 1
  · funext x
    simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

/-- Differentiate the same cutoff incoming wave in the original height
coordinate. This formula is valid at all complex parameters. -/
theorem radial_cutoff_defect_explicit (s : ℂ) (T : ℝ) {y : ℝ} (hy : 0 < y) :
    -(((y^2 : ℝ) : ℂ))*iteratedDeriv 2 (incomingCuspRadialProfile s T) y -
      s*(1-s)*incomingCuspRadialProfile s T y =
        (incomingCuspDefectConstant T y+s*incomingCuspDefectLinear T y)*complexLogHeightWave s y := by
  let a (t : ℝ) : ℂ := (cutoffFactor T t : ℂ)
  let a₁ (t : ℝ) : ℂ := (↑(deriv (cutoffFactor T) t : ℝ) : ℂ)
  let a₂ (t : ℝ) : ℂ := (↑(deriv (deriv (cutoffFactor T)) t : ℝ) : ℂ)
  let E := complexLogHeightWave s
  have ha (t : ℝ) : HasDerivAt a (a₁ t) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (((cutoffFactor_smooth T).differentiable (by simp)) t).hasDerivAt
  have ha₁ (t : ℝ) : HasDerivAt a₁ (a₂ t) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (((cutoffFactor_derivative_smooth T).differentiable (by simp)) t).hasDerivAt
  have hEq {t : ℝ} (ht : 0 < t) : incomingCuspRadialProfile s T t = a t*E t := by
    change (a t)*(t : ℂ)^s = a t*complexLogHeightWave s t
    rw [complexLogHeightWave_eq_cpow s ht]
  have hD : deriv (incomingCuspRadialProfile s T) =ᶠ[𝓝 y]
      (fun t : ℝ => a₁ t*E t + a t*((s/(t : ℂ))*E t)) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have hG : incomingCuspRadialProfile s T =ᶠ[𝓝 t] (fun t => a t*E t) := by
      filter_upwards [Ioi_mem_nhds ht] with w hw
      exact hEq hw
    rw [hG.deriv_eq]
    exact ((ha t).mul (hasDerivAt_logHeightWave s ht)).deriv
  have hDD := ((ha₁ y).mul (hasDerivAt_logHeightWave s hy)).add
    ((ha y).mul ((hasDerivAt_exponent_over_height s hy).mul (hasDerivAt_logHeightWave s hy)))
  change HasDerivAt (fun t : ℝ => a₁ t*E t+a t*((s/(t : ℂ))*E t)) _ y at hDD
  rw [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ',iteratedDeriv_one,hD.deriv_eq,hDD.deriv,hEq hy]
  simp only [Nat.reduceAdd,incomingCuspDefectConstant,incomingCuspDefectLinear,
    a₁,a₂,E,Pi.mul_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  <;> ring

#print axioms incomingCuspDefect_coefficients_zero_outside
#print axioms radial_cutoff_defect_explicit

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
