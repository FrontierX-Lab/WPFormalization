import Papers.WP.Proof.Analysis.CoefficientSubstitution
import Papers.WP.Proof.Analysis.CoefficientScaling
import Mathlib.Analysis.Complex.SqrtDeriv

/-! Actual Taylor coefficients of the principal inverse square root, with a
polynomial lower bound proved by its differential recurrence. -/
noncomputable section
namespace WP.Analysis
open Filter
open scoped Topology

def inverseSquareRoot (z : ℂ) : ℂ := (Complex.sqrt (1-z))⁻¹

lemma inverseSquareRoot_eq_cpow (z : ℂ) :
    inverseSquareRoot z = (1-z)^(-1/2 : ℂ) := by
  simp only [inverseSquareRoot, Complex.sqrt]
  rw [show (-1/2 : ℂ) = -(2⁻¹ : ℂ) by ring, Complex.cpow_neg]

lemma inverseSquareRoot_analytic_zero : AnalyticAt ℂ inverseSquareRoot 0 := by
  have h : AnalyticAt ℂ (fun z : ℂ => (1-z)^(-1/2 : ℂ)) 0 := by
    apply AnalyticAt.cpow (analyticAt_const.sub analyticAt_id) analyticAt_const
    simp
  simpa only [← inverseSquareRoot_eq_cpow] using h

lemma inverseSquareRoot_differential :
    (fun z : ℂ => 2*deriv inverseSquareRoot z - 2*(z*deriv inverseSquareRoot z))
      =ᶠ[𝓝 0] inverseSquareRoot := by
  have hslit : ∀ᶠ z : ℂ in 𝓝 0, 1-z ∈ Complex.slitPlane :=
    (continuous_const.sub continuous_id).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  filter_upwards [hslit] with z hz
  have hn : 1-z ≠ 0 := Complex.mem_slitPlane_iff_arg.mp hz |>.2
  have hd := ((hasDerivAt_id z).const_sub 1).cpow_const (c := (-1/2 : ℂ)) hz
  simp only [id_eq] at hd
  have hd' : deriv inverseSquareRoot z = (1/2 : ℂ)*(1-z)^(-1/2-1 : ℂ) := by
    have he : inverseSquareRoot = fun z : ℂ => (1-z)^(-1/2 : ℂ) :=
      funext inverseSquareRoot_eq_cpow
    rw [he, hd.deriv]
    ring
  have hp : (1-z)^(-1/2 : ℂ) = (1-z)^(-1/2-1 : ℂ)*(1-z) := by
    calc
      _ = (1-z)^((-1/2-1)+1 : ℂ) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hn, Complex.cpow_one]
  rw [hd', inverseSquareRoot_eq_cpow, hp]
  ring

lemma inverseSquareRoot_coeff_recurrence (n : ℕ) :
    (2*(n:ℝ)+2)*realCoeff inverseSquareRoot (n+1) =
      (2*(n:ℝ)+1)*realCoeff inverseSquareRoot n := by
  have ha := inverseSquareRoot_analytic_zero
  have hc := congrArg (PowerSeries.coeff n) (taylor_congr inverseSquareRoot_differential)
  rw [taylor_sub (f := fun z => 2*deriv inverseSquareRoot z)
    (g := fun z => 2*(z*deriv inverseSquareRoot z)) (analyticAt_const.mul ha.deriv)
    (analyticAt_const.mul (analyticAt_id.mul ha.deriv)), taylor_const_mul,
    taylor_const_mul] at hc
  simp only [map_sub, PowerSeries.coeff_C_mul, taylor_coeff] at hc
  rw [coeff_complex_euler _ ha] at hc
  have hd := congrArg (PowerSeries.coeff n) (taylor_deriv (f := inverseSquareRoot))
  simp only [taylor_coeff, PowerSeries.coeff_derivative] at hd
  rw [hd] at hc
  have hr := congrArg Complex.re hc
  simp only [Complex.sub_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, mul_zero, zero_mul, zero_add, sub_zero,
    realCoeff] at hr ⊢
  norm_num at hr
  linear_combination hr

lemma inverseSquareRoot_coeff_zero : realCoeff inverseSquareRoot 0 = 1 := by
  simp [realCoeff, WP.coeff, inverseSquareRoot]

lemma inverseSquareRoot_coeff_pos (n : ℕ) : 0 < realCoeff inverseSquareRoot n := by
  induction n with
  | zero => rw [inverseSquareRoot_coeff_zero]; norm_num
  | succ n ih =>
    have he := inverseSquareRoot_coeff_recurrence n
    have hp : 0 < (2*(n:ℝ)+1)*realCoeff inverseSquareRoot n := by positivity
    rw [← he] at hp
    exact (mul_pos_iff_of_pos_left (by positivity : (0:ℝ)<2*(n:ℝ)+2)).mp hp

lemma inverseSquareRoot_coeff_square_lower (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ 4*(n:ℝ)*(realCoeff inverseSquareRoot n)^2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he := inverseSquareRoot_coeff_recurrence 0
    rw [inverseSquareRoot_coeff_zero] at he
    norm_num at he ⊢
    nlinarith
  | succ n hn ih =>
    have he := inverseSquareRoot_coeff_recurrence n
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hs := sq_nonneg (realCoeff inverseSquareRoot n)
    have he2 := congrArg (fun t : ℝ => t^2) he
    have hm := mul_le_mul_of_nonneg_right ih (show 0≤(2*(n:ℝ)+1)^2 by positivity)
    push_cast
    nlinarith [mul_nonneg (show (0:ℝ)≤(n:ℝ)+1 by positivity)
      (sq_nonneg (realCoeff inverseSquareRoot (n+1)))]

lemma inverseSquareRoot_coeff_lower (n : ℕ) :
    1/(2*Real.sqrt ((n:ℝ)+1)) ≤ realCoeff inverseSquareRoot n := by
  have hs : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  apply (div_le_iff₀ (mul_pos (by norm_num) hs)).mpr
  by_cases hn : n = 0
  · subst n
    norm_num [inverseSquareRoot_coeff_zero]
  · have hq := inverseSquareRoot_coeff_square_lower n (by omega)
    have hr := Real.sq_sqrt (show (0:ℝ)≤(n:ℝ)+1 by positivity)
    have hb := inverseSquareRoot_coeff_pos n
    have hprod : (1:ℝ)^2 ≤ (realCoeff inverseSquareRoot n*(2*Real.sqrt ((n:ℝ)+1)))^2 := by
      rw [mul_pow, mul_pow, hr]
      nlinarith [sq_nonneg (realCoeff inverseSquareRoot n)]
    exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hprod

lemma inverseSquareRoot_scaled_coeff (ρ : ℝ) (n : ℕ) :
    realCoeff (fun z : ℂ => (Complex.sqrt (1-z/(ρ:ℂ)))⁻¹) n =
      ρ⁻¹^n*realCoeff inverseSquareRoot n := by
  convert realCoeff_comp_mul_left inverseSquareRoot ρ⁻¹ n using 1
  congr 1
  funext z
  simp only [inverseSquareRoot, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

lemma inverseSquareRoot_scaled_coeff_lower (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    ρ⁻¹^n/(2*Real.sqrt ((n:ℝ)+1)) ≤
      realCoeff (fun z : ℂ => (Complex.sqrt (1-z/(ρ:ℂ)))⁻¹) n := by
  rw [inverseSquareRoot_scaled_coeff]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
    (inverseSquareRoot_coeff_lower n) (pow_nonneg (inv_nonneg.mpr hρ.le) n)

end WP.Analysis
