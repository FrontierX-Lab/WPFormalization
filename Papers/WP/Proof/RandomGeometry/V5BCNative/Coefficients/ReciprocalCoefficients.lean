import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ReciprocalAnalytic
import Papers.WP.Proof.Analysis.BesselPositivity
import Papers.WP.Proof.Analysis.CoefficientScaling

/-! Strict positivity of EVERY actual reciprocal Taylor coefficient, from the
already proved formal Bessel ODE positivity theorem. The actual factorial jets
are identified, rather than assigning a positive formal model as a premise. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis PowerSeries

def normalizedMinusSecond (z:ℂ) : ℂ := -iteratedDeriv 2 WP.X z

def inverseMinusSecond (z:ℂ) : ℂ := (normalizedMinusSecond z)⁻¹

lemma normalizedBesselCoeff_two_one (n:ℕ) :
    normalizedBesselCoeff 2 1 n =
      (-1:ℝ)^n/((n.factorial:ℝ)*((n+1).factorial:ℝ)) := by
  induction n with
  | zero => norm_num [normalizedBesselCoeff]
  | succ n ih =>
    rw [normalizedBesselCoeff,ih]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring

lemma normalizedMinusSecond_zero : normalizedMinusSecond 0=1 := by
  have he : iteratedDeriv 2 WP.X (0:ℂ)= -1 := by simpa using iteratedDeriv_X_succ_zero 1
  simp only [normalizedMinusSecond,he,neg_neg]

lemma normalizedMinusSecond_analytic : AnalyticAt ℂ normalizedMinusSecond 0 :=
  ((iteratedDeriv_X_differentiable 2).analyticAt 0).neg

lemma normalizedMinusSecond_coeff (n:ℕ) :
    WP.coeff normalizedMinusSecond n=(normalizedBesselCoeff 2 1 n:ℝ) := by
  rw [normalizedBesselCoeff_two_one]
  unfold WP.coeff
  have hfun : normalizedMinusSecond=fun z=>(-1:ℂ)*iteratedDeriv 2 WP.X z := by
    funext z
    simp only [normalizedMinusSecond,neg_one_mul]
  rw [hfun,iteratedDeriv_const_mul_field,iteratedDeriv_X_add,
    show n+2=(n+1)+1 by omega,iteratedDeriv_X_succ_zero]
  push_cast
  rw [pow_succ]
  ring

lemma normalizedMinusSecond_taylor :
    taylor normalizedMinusSecond=
      PowerSeries.map Complex.ofRealHom (normalizedBesselSeries 2 1) := by
  ext n
  simp only [taylor_coeff,coeff_map,normalizedBesselSeries,coeff_mk,
    Complex.ofRealHom_eq_coe]
  exact normalizedMinusSecond_coeff n

lemma inverseMinusSecond_coeff (n:ℕ) :
    WP.coeff inverseMinusSecond n=
      (PowerSeries.coeff n (normalizedBesselSeries 2 1)⁻¹:ℝ) := by
  have hconst : constantCoeff (normalizedBesselSeries 2 1)≠0 := by
    rw [normalizedBessel_constant]
    exact one_ne_zero
  have he : taylor inverseMinusSecond=
      PowerSeries.map Complex.ofRealHom (normalizedBesselSeries 2 1)⁻¹ := by
    rw [show inverseMinusSecond=fun z=>(normalizedMinusSecond z)⁻¹ by rfl,
      taylor_inv normalizedMinusSecond_analytic (by rw [normalizedMinusSecond_zero];exact one_ne_zero),
      normalizedMinusSecond_taylor,←map_inv_ofReal _ hconst]
  simpa only [taylor_coeff,coeff_map,Complex.ofRealHom_eq_coe] using
    congrArg (PowerSeries.coeff n) he

lemma coeff_real_scale (f:ℂ→ℂ) (c:ℝ) (n:ℕ) :
    WP.coeff (fun z=>f ((c:ℂ)*z)) n=((c^n:ℝ):ℂ)*WP.coeff f n := by
  unfold WP.coeff
  rw [iteratedDeriv_comp_mul_left,mul_zero,mul_div_assoc]
  push_cast
  rfl

lemma besselReciprocal_coeff (n:ℕ) :
    WP.coeff besselReciprocal n=
      ((Real.pi^2)^n*PowerSeries.coeff n (normalizedBesselSeries 2 1)⁻¹:ℝ) := by
  have he : besselReciprocal=fun z=>inverseMinusSecond ((Real.pi^2:ℝ)*z) := by
    funext z
    simp only [besselReciprocal,inverseMinusSecond,normalizedMinusSecond,Complex.ofReal_pow]
  rw [he,coeff_real_scale,inverseMinusSecond_coeff]
  push_cast
  rfl

lemma besselReciprocal_coeff_positive (n:ℕ) :
    (WP.coeff besselReciprocal n).im=0 ∧ 0<(WP.coeff besselReciprocal n).re := by
  rw [besselReciprocal_coeff]
  simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
  exact mul_pos (pow_pos (sq_pos_of_pos Real.pi_pos) n)
    (normalizedBessel_inv_pos 2 1 (by norm_num) (by norm_num) n)

end WP.V5.Brownian.BC.CoefficientRoot
