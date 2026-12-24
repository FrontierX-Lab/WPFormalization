import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Polar changes of variables for the finite power charts of the original
one-point Weierstrass orbifold. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.Geometry.ComplexPolarPower

private theorem polarCoord_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = r * Complex.exp (θ * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]

private theorem polarCoord_pow (r θ : ℝ) (m : ℕ) :
    Complex.polarCoord.symm (r, θ) ^ m =
      Complex.polarCoord.symm (r ^ m, (m : ℝ) * θ) := by
  simp only [polarCoord_exp, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- The pullback of an angular integrand by a positive integral winding
has the same angular integral over a full turn. The branch seam is a
Lebesgue null endpoint. -/
theorem angularIntegral_mul_nat {f : ℝ → ℝ} (hperiod : Function.Periodic f (2 * Real.pi))
    (hintegrable : ∀ a b, IntervalIntegrable f volume a b) {m : ℕ} (hm : 0 < m) :
    ∫ θ in Ioo (-Real.pi) Real.pi, f ((m : ℝ) * θ) =
      ∫ θ in Ioo (-Real.pi) Real.pi, f θ := by
  have h₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have endpoints : (m : ℝ) * Real.pi =
      (m : ℝ) * -Real.pi + (m : ℤ) • (2 * Real.pi) := by
    simp only [zsmul_eq_mul, Int.cast_natCast]
    ring
  have fullTurn : (∫ θ in (m : ℝ) * -Real.pi..(m : ℝ) * Real.pi, f θ) =
      (m : ℝ) * ∫ θ in -Real.pi..Real.pi, f θ := by
    rw [endpoints, hperiod.intervalIntegral_add_zsmul_eq (m : ℤ) _ hintegrable,
      hperiod.intervalIntegral_add_eq ((m : ℝ) * -Real.pi) (-Real.pi)]
    have hEnd : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hEnd, zsmul_eq_mul, Int.cast_natCast]
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp]
  rw [intervalIntegral.integral_comp_mul_left _ h₀, fullTurn, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ h₀, one_mul]

private theorem continuous_polar : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
  have h : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
      fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
    funext fun p => polarCoord_exp p.1 p.2
  rw [h]
  fun_prop

private theorem integrable_polar {g : ℂ → ℝ} (hg : Measurable g) (h : Integrable g) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * g (Complex.polarCoord.symm p)) polarCoord.target := by
  refine ⟨(measurable_fst.mul (hg.comp continuous_polar.measurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  calc
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
        ENNReal.ofReal ‖g (Complex.polarCoord.symm p)‖ := by
      apply setLIntegral_congr_fun
      · rw [polarCoord_target]
        exact measurableSet_Ioi.prod measurableSet_Ioo
      · intro p hp
        have hr : 0 < p.1 := (show p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi by
          simpa only [polarCoord_target] using hp).1
        change ‖p.1 * g (Complex.polarCoord.symm p)‖ₑ =
          ENNReal.ofReal p.1 • ENNReal.ofReal ‖g (Complex.polarCoord.symm p)‖
        rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg hr.le,
          ENNReal.ofReal_mul hr.le, smul_eq_mul]
    _ = ∫⁻ z : ℂ, ‖g z‖ₑ := by
      simpa only [ofReal_norm] using
        Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖g z‖)
    _ < ∞ := h.hasFiniteIntegral

private def polarRadialDensity (g : ℂ → ℝ) (r : ℝ) : ℝ :=
  r * ∫ θ in Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (r, θ))

private theorem integral_eq_polarRadialDensity {g : ℂ → ℝ} (hg : Measurable g)
    (h : Integrable g) :
    (∫ z : ℂ, g z) = ∫ r in Ioi (0 : ℝ), polarRadialDensity g r := by
  have hP := integrable_polar hg h
  rw [polarCoord_target, Measure.volume_eq_prod] at hP
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  simp only [smul_eq_mul]
  rw [setIntegral_prod _ hP]
  simp only [polarRadialDensity, integral_const_mul]

/-- The real Jacobian density of the nonconstant complex power map. -/
def powerJacobian (m : ℕ) (z : ℂ) : ℝ := (m : ℝ) ^ 2 * ‖z‖ ^ (2 * m - 2)

private theorem radialDensity_power {m : ℕ} (hm : 0 < m) (g : ℂ → ℝ)
    (hθ : ∀ r a b, IntervalIntegrable (fun θ => g (Complex.polarCoord.symm (r, θ))) volume a b)
    {r : ℝ} (hr : 0 < r) :
    polarRadialDensity (fun z => powerJacobian m z * g (z ^ m)) r =
      (m : ℝ) * (((m : ℝ) * r ^ (m - 1)) * polarRadialDensity g (r ^ m)) := by
  let orbit (θ : ℝ) := g (Complex.polarCoord.symm (r ^ m, θ))
  have hperiod : Function.Periodic orbit (2 * Real.pi) := by
    intro θ
    simpa only [orbit, polarCoord_exp, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using
      congrArg (fun e : ℂ => g (((r ^ m : ℝ) : ℂ) * e)) (Complex.exp_mul_I_periodic (θ : ℂ))
  have hAngular := angularIntegral_mul_nat hperiod (hθ (r ^ m)) hm
  have hPow : r * r ^ (2 * m - 2) = r ^ (m - 1) * r ^ m := by
    rw [← pow_add, show (m - 1) + m = (2 * m - 2) + 1 by omega, pow_succ, mul_comm]
  simp only [polarRadialDensity, powerJacobian, Complex.norm_polarCoord_symm, abs_of_pos hr,
    polarCoord_pow, integral_const_mul]
  rw [show (∫ θ in Ioo (-Real.pi) Real.pi,
     g (Complex.polarCoord.symm (r ^ m, (m : ℝ) * θ))) =
       ∫ θ in Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (r ^ m, θ)) from hAngular]
  calc
    _ = (m : ℝ) ^ 2 * (r * r ^ (2 * m - 2)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (r ^ m, θ)) := by ring
    _ = _ := by rw [hPow]; ring

/-- Push a top-degree integral through the actual complex power chart.
Its degree is the number of angular turns. The polar charts omit only
Lebesgue null sets. -/
theorem integral_powerJacobian {m : ℕ} (hm : 0 < m) (g : ℂ → ℝ)
    (hg : Measurable g) (h : Integrable g)
    (hPower : Integrable (fun z => powerJacobian m z * g (z ^ m)))
    (hθ : ∀ r a b, IntervalIntegrable (fun θ => g (Complex.polarCoord.symm (r, θ))) volume a b) :
    (∫ z : ℂ, powerJacobian m z * g (z ^ m)) = (m : ℝ) * ∫ z : ℂ, g z := by
  have hJac : Measurable (powerJacobian m) := by unfold powerJacobian; fun_prop
  have hMeasurable : Measurable (fun z => powerJacobian m z * g (z ^ m)) :=
    hJac.mul (hg.comp (measurable_id.pow_const m))
  rw [integral_eq_polarRadialDensity hMeasurable hPower, integral_eq_polarRadialDensity hg h]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hExp : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  calc
    _ = (m : ℝ) * ∫ r in Ioi (0 : ℝ),
        ((m : ℝ) * r ^ ((m : ℝ) - 1)) * polarRadialDensity g (r ^ (m : ℝ)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      rw [radialDensity_power hm g hθ hr, hExp]
      simp only [Real.rpow_natCast]
    _ = _ := by
      congr 1
      simpa only [smul_eq_mul] using integral_comp_rpow_Ioi_of_pos
        (g := polarRadialDensity g) hmR

end WP.Geometry.ComplexPolarPower
