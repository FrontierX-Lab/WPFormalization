import Mathlib
import Papers.WP.Proof.Analysis.GammaRatioLogGevrey
import Papers.WP.Proof.Analysis.PoissonNormalizer
import Papers.WP.Proof.Analysis.V5GevreyOneLinearOperations
import Papers.WP.Proof.HigherOrder.FirstOrder
import Papers.WP.Proof.HigherOrder.LowOrderAlgebra
import Papers.WP.Proof.Analysis.GevreyOneLog
import Papers.WP.Proof.HigherOrder.EndpointInsertionMatching
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.Extraction
import Papers.WP.Proof.Analysis.GammaBinetExpansion
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Classical statement initialization. Fixed-order constants may depend on
that order. Neither these declarations nor the exact integrals license the
paper's growing-order Gevrey conclusions. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators PowerSeries
namespace WP.V5.Task2.HigherOrder
open WP WP.HigherOrder PowerSeries

/-- The real Bernoulli polynomial, in Mathlib's B1=-1/2 convention. -/
def bernoulliPolynomialReal (n : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (Nat.choose n k : ℝ)*(bernoulli k : ℝ)*a^(n-k)

/-- Normalized Gamma star, using the positive-real power. -/
def gammaStar (x : ℝ) : ℝ :=
  Real.Gamma x*Real.exp x/(Real.sqrt (2*Real.pi)*Real.rpow x (x-1/2))

-- On a neighborhood of x, a fixed exponential moment dominates the derivative.
private theorem binet_laplace_derivative (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => -t * Real.exp (-x*t) * WP.Analysis.gammaBinetKernel t) (Ioi 0) ∧
    HasDerivAt WP.Analysis.gammaBinetLaplace
      (∫ t in Ioi (0:ℝ), -t * Real.exp (-x*t) * WP.Analysis.gammaBinetKernel t) x := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (y t : ℝ) := Real.exp (-y*t) * WP.Analysis.gammaBinetKernel t
  let F' (y t : ℝ) := -t * F y t
  let bound (t : ℝ) := t * Real.exp (-(x/2)*t) * (1/12)
  have hF (y : ℝ) : Measurable (F y) := by
    dsimp [F, WP.Analysis.gammaBinetKernel]; fun_prop
  have hF' (y : ℝ) : Measurable (F' y) := (measurable_id.neg).mul (hF y)
  have hB : Integrable bound μ := by
    have h := WP.Analysis.laplace_monomial_integrable 1 (x/2) (by norm_num) (half_pos hx) 1
    simpa [bound, μ, neg_mul, mul_assoc, mul_comm, mul_left_comm] using h.mul_const (1/12)
  have hdom : ∀ᵐ t ∂μ, ∀ y ∈ Ioi (x/2), ‖F' y t‖ ≤ bound t := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    intro y hy
    have hy' : x/2 < y := hy
    have hExp : Real.exp (-y*t) ≤ Real.exp (-(x/2)*t) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right hy'.le ht'.le
    dsimp only [F', F, bound]
    simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht', abs_of_pos (Real.exp_pos _)]
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hExp ht'.le)
      (WP.Analysis.abs_gammaBinetKernel_le_one_div_twelve t ht')
      (abs_nonneg _) (by positivity)
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ Ioi (x/2), HasDerivAt (F · t) (F' y t) y := by
    filter_upwards with t y _
    have hStart := ((hasDerivAt_id y).neg.mul_const t)
    have hComp := (Real.hasDerivAt_exp (-y*t)).comp y hStart
    simpa [F, F', Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
      hComp.mul_const (WP.Analysis.gammaBinetKernel t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hx)) (Eventually.of_forall fun y => (hF y).aestronglyMeasurable)
    (WP.Analysis.gammaBinetKernel_laplace_bound x hx).1 (hF' x).aestronglyMeasurable
    hdom hB hdiff
  unfold WP.Analysis.gammaBinetLaplace
  simpa only [μ, F', F, IntegrableOn, mul_assoc] using h

private lemma digamma_kernel_eq (t : ℝ) (ht : 0 < t) :
    -t * WP.Analysis.gammaBinetKernel t - 1/2 =
      1/t-1/(1-Real.exp (-t)) := by
  have he : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht).ne'
  have ht' : 1 - Real.exp (-t) ≠ 0 := sub_ne_zero.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne'
  rw [Real.exp_neg] at ht' ⊢
  unfold WP.Analysis.gammaBinetKernel
  field_simp [ht.ne', he, ht', Real.exp_ne_zero]
  ring

/-- Both exact combined integrands, with absolute convergence stated explicitly. -/
theorem exact_binet_digamma (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x*t)*
      ((1/(Real.exp t-1)-1/t+1/2)/t)) (Ioi 0) ∧
    Real.log (Real.Gamma x) = (x-1/2)*Real.log x-x+Real.log (2*Real.pi)/2 +
      ∫ t in Ioi (0:ℝ), Real.exp (-x*t)*((1/(Real.exp t-1)-1/t+1/2)/t) ∧
    IntegrableOn (fun t : ℝ => Real.exp (-x*t)*(1/t-1/(1-Real.exp (-t)))) (Ioi 0) ∧
    deriv Real.Gamma x/Real.Gamma x = Real.log x +
      ∫ t in Ioi (0:ℝ), Real.exp (-x*t)*(1/t-1/(1-Real.exp (-t))) := by
  have hB := WP.Analysis.gammaBinetKernel_laplace_bound x hx
  have hEq : ∀ y > 0, Real.log (Real.Gamma y) =
      WP.Analysis.logGammaMain y + WP.Analysis.gammaBinetLaplace y := by
    intro y hy
    exact sub_eq_iff_eq_add'.mp (WP.Analysis.gammaStirlingLogError_eq_binet y hy)
  have hLog := hEq x hx
  rw [WP.Analysis.logGammaMain, Real.log_sqrt (by positivity)] at hLog
  obtain ⟨hInt, hDL⟩ := binet_laplace_derivative x hx
  let f (t : ℝ) := -t * Real.exp (-x*t) * WP.Analysis.gammaBinetKernel t
  let g (t : ℝ) := (1/2) * Real.exp (-x*t)
  have hExp : IntegrableOn (fun t : ℝ => Real.exp (-x*t)) (Ioi 0) := by
    simpa [neg_mul] using WP.Analysis.laplace_monomial_integrable 1 x (by norm_num) hx 0
  have hGint : IntegrableOn g (Ioi 0) := hExp.const_mul _
  have hAE : (f - g) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      (fun t : ℝ => Real.exp (-x*t)*(1/t-1/(1-Real.exp (-t)))) := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    dsimp [f,g]
    rw [← digamma_kernel_eq t ht]
    ring
  refine ⟨hB.1, hLog, (hInt.sub hGint).congr hAE, ?_⟩
  have hAtGamma : DifferentiableAt ℝ Real.Gamma x := by
    apply Real.differentiableAt_Gamma
    intro m hm
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hDΓ : HasDerivAt (fun y => Real.log (Real.Gamma y))
      (deriv Real.Gamma x / Real.Gamma x) x := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_log (Real.Gamma_pos_of_pos hx).ne').comp x hAtGamma.hasDerivAt
  have hDM : HasDerivAt WP.Analysis.logGammaMain (Real.log x-(1/2)/x) x := by
    unfold WP.Analysis.logGammaMain
    have h := (((hasDerivAt_id x).sub_const (1/2)).mul (Real.hasDerivAt_log hx.ne') |>.sub
      (hasDerivAt_id x)).add_const (Real.log (Real.sqrt (2*Real.pi)))
    have hSlope : 1 * Real.log x + (id x - 1/2) * x⁻¹ - 1 = Real.log x - (1/2)/x := by
      simp only [id_eq]
      field_simp [hx.ne']
      ring
    rw [hSlope] at h
    exact h
  have hEventually : (fun y => WP.Analysis.logGammaMain y + WP.Analysis.gammaBinetLaplace y)
      =ᶠ[𝓝 x] (fun y => Real.log (Real.Gamma y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hEq y hy).symm
  have hDeriv := hDΓ.unique ((hDM.add hDL).congr_of_eventuallyEq hEventually.symm)
  have hIntegralExp : (∫ t in Ioi (0:ℝ), Real.exp (-x*t)) = 1/x := by
    simpa [neg_mul] using WP.Analysis.laplace_monomial_integral 1 x (by norm_num) hx 0
  have hGI : (∫ t in Ioi (0:ℝ), g t) = (1/2)/x := by
    dsimp [g]
    rw [integral_const_mul, hIntegralExp]
    ring
  rw [← integral_congr_ae hAE]
  change deriv Real.Gamma x / Real.Gamma x =
    Real.log x + (∫ t in Ioi (0:ℝ), f t - g t)
  have hFint : IntegrableOn f (Ioi 0) := hInt
  rw [integral_sub hFint hGint, hGI, hDeriv]
  change Real.log x - (1/2)/x + (∫ t in Ioi (0:ℝ), f t) = _
  ring

namespace FixedStirling

open WP.Analysis

-- Evaluating the generating identity at the real shift gives its exact Laplace coefficients.
private def bernSeries (a : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => Polynomial.aeval (a : ℂ)
    ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)

private theorem bernSeries_coeff (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (bernSeries a) =
      (bernoulliPolynomialReal n a : ℂ) / (n.factorial : ℂ) := by
  rw [bernSeries, PowerSeries.coeff_mk, map_smul, Algebra.smul_def]
  have e (q : ℚ) : (algebraMap ℚ ℂ) q = (q : ℂ) :=
    congrArg (fun f : ℚ →+* ℂ => f q) (Subsingleton.elim _ (Rat.castHom ℂ))
  have h : Polynomial.aeval (a : ℂ) (Polynomial.bernoulli n) =
      (bernoulliPolynomialReal n a : ℂ) := by
    simp only [Polynomial.bernoulli, map_sum, Polynomial.aeval_monomial, e,
      bernoulliPolynomialReal]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, e]
  push_cast
  ring

private theorem bernSeries_gen (a : ℝ) :
    PowerSeries.rescale (-1) (bernSeries a) *
      (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℂ)) =
    PowerSeries.X * PowerSeries.rescale (-(a : ℂ)) (PowerSeries.exp ℂ) := by
  have hs := congrArg (PowerSeries.rescale (-1 : ℂ))
    (Polynomial.bernoulli_generating_function (a : ℂ))
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_rescale,
    mul_neg_one, map_neg, neg_one_mul] at hs
  unfold bernSeries
  linear_combination -hs

private theorem quotient_bern (a : ℝ) :
    PowerSeries.X * taylor (gammaRatioQuotient a) =
      PowerSeries.rescale (-1) (bernSeries 0) - PowerSeries.rescale (-1) (bernSeries a) := by
  let D : PowerSeries ℂ := 1 - PowerSeries.rescale (-1) (PowerSeries.exp ℂ)
  have hD : D ≠ 0 := by
    intro hd
    have he := congrArg (PowerSeries.coeff 1) hd
    norm_num [D, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at he
  apply mul_right_cancel₀ hD
  rw [mul_assoc, show taylor (gammaRatioQuotient a) * D =
      1 - PowerSeries.rescale (-(a : ℂ)) (PowerSeries.exp ℂ) from
        gammaRatioQuotient_taylor_exp_identity a]
  unfold D
  rw [sub_mul, bernSeries_gen 0, bernSeries_gen a]
  simp only [Complex.ofReal_zero, neg_zero, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, mul_one]
  ring

private def ratioLog (a : ℝ) : Series := PowerSeries.mk fun n =>
  if n = 0 then 0 else
    (-1 : ℝ) ^ (n + 1) * (bernoulliPolynomialReal (n + 1) a - bernoulliPolynomialReal (n + 1) 0) /
      ((n : ℝ) * (n + 1))

private theorem kernel_coeff (a : ℝ) (n : ℕ) :
    WP.realCoeff (gammaRatioKernel a) n * (n.factorial : ℝ) =
      PowerSeries.coeff (n + 1) (ratioLog a) := by
  have hq := congrArg (PowerSeries.coeff (n + 1 + 1)) (quotient_bern a)
  simp only [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_rescale, bernSeries_coeff,
    taylor_coeff] at hq
  have hk := congrArg (PowerSeries.coeff (n + 1)) (gammaRatioKernel_taylor_identity a)
  simp only [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C,
    ite_eq_right (show n + 1 ≠ 0 by omega), zero_sub, taylor_coeff] at hk
  rw [hq] at hk
  have he : WP.coeff (gammaRatioKernel a) n * (n.factorial : ℂ) =
      ((PowerSeries.coeff (n + 1) (ratioLog a) : ℝ) : ℂ) := by
    rw [hk, ratioLog, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    have hn2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (show n + 1 + 1 ≠ 0 by omega)
    field_simp
    ring
  simpa [WP.realCoeff, Complex.mul_re] using congrArg Complex.re he


private theorem ratio_gevrey (a : ℝ) (ha : 0 < a) :
    GevreyOneAsymptotic
      (fun x => Real.log (Real.Gamma (x + a)) - Real.log (Real.Gamma x) - a * Real.log x)
      (ratioLog a) := by
  obtain ⟨M, B, hM, hB, hbound⟩ := gammaLogRatioKernel_global_taylor_bound a ha
  refine ⟨M, B + 1, 1, 1, hM, by positivity, zero_lt_one, zero_lt_one, ?_⟩
  intro N x hx _
  have hx' := zero_lt_one.trans_le hx
  let c := WP.realCoeff (gammaRatioKernel a)
  let p (t : ℝ) := ∑ i ∈ Finset.range N, c i * t ^ i
  let R (t : ℝ) := WP.External.gammaLogRatioKernel a t - p t
  have hm : AEStronglyMeasurable R (volume.restrict (Ioi 0)) := by
    have : Measurable R := by dsimp [R, p, WP.External.gammaLogRatioKernel]; fun_prop
    exact this.aestronglyMeasurable
  have hb : ∀ t ∈ Ioi 0, ‖R t‖ ≤ M * B ^ N * t ^ N := by
    intro t ht
    simpa only [R, p, c, Real.norm_eq_abs] using hbound N t ht
  have hw := laplace_power_remainder_bound R (Ioi 0) measurableSet_Ioi (by rfl)
    1 x (M * B ^ N) N zero_lt_one hx' (by positivity) hm hb
  have hg (n : ℕ) : (1 / x) ^ (1 + (n : ℝ)) * Real.Gamma (1 + (n : ℝ)) =
      (n.factorial : ℝ) / x ^ (n + 1) := by
    rw [add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast,
      div_pow, one_pow]
    ring
  have hi (i : ℕ) : IntegrableOn
      (fun t : ℝ => Real.exp (-(x * t)) * t ^ i) (Ioi 0) := by
    simpa using laplace_monomial_integrable 1 x zero_lt_one hx' i
  have hp : (fun t => Real.exp (-(x * t)) * p t) =
      fun t => ∑ i ∈ Finset.range N, c i * (Real.exp (-(x * t)) * t ^ i) := by
    funext t
    dsimp only [p]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hpi : ∀ i ∈ Finset.range N, IntegrableOn
      (fun t : ℝ => c i * (Real.exp (-(x * t)) * t ^ i)) (Ioi 0) :=
    fun i _ => (hi i).const_mul _
  have hpoly : (∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * p t) =
      inversePowerTruncation (ratioLog a) N x := by
    rw [hp, integral_finsetSum _ hpi, inversePowerTruncation, Finset.sum_range_succ']
    have hz : PowerSeries.coeff 0 (ratioLog a) = 0 := by rw [ratioLog, PowerSeries.coeff_mk]; simp
    rw [hz, zero_div, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := laplace_monomial_integral 1 x zero_lt_one hx' i
    simp only [sub_self, Real.rpow_zero, mul_one, hg] at he
    rw [integral_const_mul, he, ← kernel_coeff, mul_div_assoc]
  obtain ⟨hI, hE⟩ := WP.External.log_gamma_ratio_laplace x a hx' ha
  simp only [neg_mul] at hI hE
  have hi' : IntegrableOn (fun t => Real.exp (-(x * t)) * p t) (Ioi 0) := by
    rw [hp]
    exact integrable_finsetSum _ hpi
  dsimp only
  rw [hE, ← hpoly, ← integral_sub hI hi']
  simp only [← mul_sub]
  have hrem := hw.2
  simp only [sub_self, Real.rpow_zero, mul_one, smul_eq_mul, Real.norm_eq_abs,
    hg] at hrem
  refine hrem.trans ?_
  rw [← mul_div_assoc]
  gcongr
  · exact (pow_le_pow_left₀ hB.le (le_add_of_nonneg_right zero_le_one) N).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ N))
  · exact Nat.le_succ _

private theorem b_rat (n : ℕ) (a : ℚ) :
    bernoulliPolynomialReal n a = ((Polynomial.bernoulli n).eval a : ℚ) := by
  simp only [bernoulliPolynomialReal, Polynomial.bernoulli, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

-- Density enters only in this polynomial identity, before any analytic estimates.
private theorem b_step (n : ℕ) (a : ℝ) :
    bernoulliPolynomialReal n (a + 1) =
      bernoulliPolynomialReal n a + n * a ^ (n - 1) := by
  have h : (fun a : ℝ => bernoulliPolynomialReal n (a + 1)) =
      (fun a : ℝ => bernoulliPolynomialReal n a + n * a ^ (n - 1)) := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).equalizer
    · unfold bernoulliPolynomialReal
      fun_prop
    · unfold bernoulliPolynomialReal
      fun_prop
    funext q
    dsimp only [Function.comp_apply]
    rw [show (q : ℝ) + 1 = ((1 + q : ℚ) : ℝ) by push_cast; ring, b_rat, b_rat,
      Polynomial.bernoulli_eval_one_add]
    push_cast
    rfl
  exact congrFun h a

private def shifted (a : ℝ) : Series := -poissonStirlingLog + ratioLog a

private def shiftedValue (a x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + a)) - (x + a - 1 / 2) * Real.log x + x - Real.log (2 * Real.pi) / 2

private theorem shifted_coeff (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (shifted a) =
      if n = 0 then 0 else
        (-1 : ℝ) ^ (n + 1) * bernoulliPolynomialReal (n + 1) a / ((n : ℝ) * (n + 1)) := by
  by_cases hn : n = 0
  · subst n
    simp [shifted, ratioLog, poissonStirlingLog]
  have hb : bernoulliPolynomialReal (n + 1) 0 = (bernoulli (n + 1) : ℝ) := by
    simpa using b_rat (n + 1) 0
  simp only [shifted, map_add, map_neg, poissonStirlingLog, ratioLog, PowerSeries.coeff_mk,
    ite_eq_right hn, hb]
  by_cases ho : Odd n
  · rw [ite_eq_left ho, (ho.add_odd odd_one).neg_one_pow]
    ring
  rw [ite_eq_right ho]
  have he : Even n := Nat.not_odd_iff_even.mp ho
  rw [bernoulli_eq_zero_of_odd (he.add_odd odd_one) (by omega : 1 < n + 1), Rat.cast_zero]
  simp

private theorem shifted_positive (a : ℝ) (ha : 0 < a) :
    GevreyOneAsymptotic (shiftedValue a) (shifted a) := by
  have h := GevreyOneAsymptotic.add _ _ _ _
    (GevreyOneAsymptotic.neg _ _ poissonLogNormalizer_gevrey_one) (ratio_gevrey a ha)
  apply GevreyOneAsymptotic.congr _ _ _ h
  exact Eventually.of_forall fun x => by
    dsimp only [shiftedValue, poissonLogNormalizer]
    ring

private def linearLog (b : ℝ) : Series := finiteLog (1 + C b * PowerSeries.X)

private theorem linear_log_gevrey (b : ℝ) :
    GevreyOneAsymptotic (fun h : ℝ => Real.log (1 + b / h)) (linearLog b) := by
  have ha : AnalyticAt ℂ (fun z : ℂ => 1 + (b : ℂ) * z) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hlin : GevreyOneAsymptotic (fun h : ℝ => 1 + b / h) (1 + C b * PowerSeries.X) := by
    apply GevreyOneAsymptotic.of_analytic_at_zero _ _ (fun z : ℂ => 1 + (b : ℂ) * z)
      ha (by simpa using endpointInsertion_taylor_linear b)
    intro h _
    push_cast
    ring
  exact GevreyOneAsymptotic.log_unit _ _ hlin (by simp)

private theorem linearLog_coeff (b : ℝ) (n : ℕ) :
    PowerSeries.coeff n (linearLog b) =
      if n = 0 then 0 else (-1 : ℝ) ^ (n + 1) * b ^ n / (n : ℝ) := by
  simp only [linearLog, finiteLog, PowerSeries.coeff_mk]
  have hp (j : ℕ) : PowerSeries.coeff n (((1 + C b * PowerSeries.X : Series) - 1) ^ j) =
      if n = j then b ^ j else 0 := by
    simp only [add_sub_cancel_left, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    split_ifs <;> simp_all
  simp_rw [hp]
  by_cases hn : n = 0
  · subst n
    simp
  rw [ite_eq_right hn, Finset.sum_eq_single n]
  · simp
  · intro j _ hj
    simp only [ite_eq_right (Ne.symm hj), mul_zero, zero_div]
  · exact fun h => False.elim (h (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

private theorem shifted_step (a : ℝ) : shifted (a + 1) = shifted a + linearLog a := by
  ext n
  rw [map_add, shifted_coeff, shifted_coeff, linearLog_coeff]
  by_cases hn : n = 0
  · simp [hn]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [ite_eq_right hn, b_step, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

-- The Gamma recurrence propagates the expansion by a unit shift.
private theorem shifted_down (a : ℝ)
    (h : GevreyOneAsymptotic (shiftedValue (a + 1)) (shifted (a + 1))) :
    GevreyOneAsymptotic (shiftedValue a) (shifted a) := by
  have e := GevreyOneAsymptotic.add _ _ _ _ h
    (GevreyOneAsymptotic.neg _ _ (linear_log_gevrey a))
  rw [shifted_step, add_neg_cancel_right] at e
  apply GevreyOneAsymptotic.congr _ _ _ e
  filter_upwards [eventually_ge_atTop (max 1 (1 - a))] with x hx
  have hx' : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have ha : 0 < x + a := by linarith [(le_max_right _ _).trans hx]
  have hp : 0 < 1 + a / x := by
    rw [show 1 + a / x = (x + a) / x by field_simp]
    exact div_pos ha hx'
  have ht : Real.log (x + a) = Real.log x + Real.log (1 + a / x) := by
    calc
      _ = Real.log (x * (1 + a / x)) := by congr 1; field_simp
      _ = _ := Real.log_mul hx'.ne' hp.ne'
  dsimp only [shiftedValue]
  rw [← add_assoc x a 1, Real.Gamma_add_one ha.ne',
    Real.log_mul ha.ne' (Real.Gamma_pos_of_pos ha).ne', ht]
  ring

private theorem shifted_all (a : ℝ) :
    GevreyOneAsymptotic (shiftedValue a) (shifted a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  induction n generalizing a with
  | zero =>
    apply shifted_positive
    push_cast at hn
    linarith
  | succ n ih =>
    apply shifted_down
    apply ih
    push_cast at hn
    linarith

-- A fixed order leaves a compact initial interval outside the Gevrey window.
private theorem extend_fixed {F : ℝ → ℝ} {f : Series} {b : ℝ}
    (hb : 1 ≤ b) (hF : ContinuousOn F (Ici b)) (h : GevreyOneAsymptotic F f) (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, b ≤ x →
      |F x - inversePowerTruncation f K x| ≤ M / x ^ (K + 1) := by
  obtain ⟨C, B, c, H, hC, hB, hc, _, h⟩ := h
  let A := max H ((K : ℝ) / c)
  let E := C * B ^ (K + 1) * ((K + 1).factorial : ℝ)
  have hE : 0 < E := by unfold E; positivity
  have hi : ContinuousOn (inversePowerTruncation f K) (Icc b A) := by
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans_le (hb.trans hx.1)
    apply ContinuousAt.continuousWithinAt
    unfold inversePowerTruncation
    fun_prop (disch := positivity)
  have hs : ContinuousOn (fun x => (F x - inversePowerTruncation f K x) * x ^ (K + 1))
      (Icc b A) :=
    ((hF.mono Icc_subset_Ici_self).sub hi).mul (continuousOn_id.pow _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  refine ⟨max E M, hE.trans_le (le_max_left _ _), fun x hx => ?_⟩
  have hx' : 0 < x := zero_lt_one.trans_le (hb.trans hx)
  rcases le_total x A with hle | hge
  · apply (le_div_iff₀ (by positivity)).mpr
    have hm := hM x ⟨hx, hle⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx' _)] at hm
    exact hm.trans (le_max_right _ _)
  · have hw : (K : ℝ) ≤ c * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hge)
    exact (h K x ((le_max_left _ _).trans hge) hw).trans
      (div_le_div_of_nonneg_right (le_max_left E M) (by positivity))

private theorem gamma_cont {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x := by
  apply DifferentiableAt.continuousAt (𝕜 := ℝ)
  apply Real.differentiableAt_Gamma
  intro m hm
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem shifted_error (a : ℝ) (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, max 1 (1 - a) ≤ x →
      |Real.log (Real.Gamma (x + a)) - (x + a - 1/2) * Real.log x + x - Real.log (2 * Real.pi) / 2 -
        ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m + 1) * bernoulliPolynomialReal (m + 1) a /
          ((m : ℝ) * (m + 1) * x ^ m)| ≤ M / x ^ (K + 1) := by
  have hc : ContinuousOn (shiftedValue a) (Ici (max 1 (1 - a))) := by
    intro x hx
    have hx' := zero_lt_one.trans_le ((le_max_left _ _).trans (mem_Ici.mp hx))
    have ha : 0 < x + a := by linarith [(le_max_right _ _).trans (mem_Ici.mp hx)]
    have hg : ContinuousAt (fun t => Real.log (Real.Gamma (t + a))) x :=
      ((gamma_cont ha).comp (f := fun t : ℝ => t + a) (x := x) (by fun_prop)).log
        (Real.Gamma_pos_of_pos ha).ne'
    apply ContinuousAt.continuousWithinAt
    exact ((hg.sub (((continuousAt_id.add continuousAt_const).sub continuousAt_const).mul
      (continuousAt_id.log hx'.ne'))).add continuousAt_id).sub continuousAt_const
  obtain ⟨M, hM, h⟩ := extend_fixed (le_max_left _ _) hc (shifted_all a) K
  refine ⟨M, hM, fun x hx => ?_⟩
  have he : inversePowerTruncation (shifted a) K x =
      ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (m + 1) * bernoulliPolynomialReal (m + 1) a /
        ((m : ℝ) * (m + 1) * x ^ m) := by
    clear h
    induction K with
    | zero => simp [inversePowerTruncation, shifted_coeff]
    | succ k ih =>
      unfold inversePowerTruncation at *
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        shifted_coeff, ite_eq_right (Nat.succ_ne_zero k), div_div]
  rw [← he]
  exact h x hx

private theorem gammaStar_eq (x : ℝ) (hx : 0 < x) :
    gammaStar x = Real.exp (-poissonLogNormalizer x) := by
  have hg := Real.Gamma_pos_of_pos hx
  have hstar : gammaStar x = Real.Gamma x * Real.exp x /
      (Real.sqrt (2 * Real.pi) * x ^ (x - 1 / 2)) := rfl
  have hd : 0 < gammaStar x := by rw [hstar]; positivity
  rw [← Real.exp_log hd]
  congr 1
  rw [hstar, poissonLogNormalizer]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_rpow hx,
    Real.log_exp]
  ring

private theorem gammaStar_error (K : ℕ) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ x : ℝ, 1 ≤ x →
      |gammaStar x -
        ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j (finiteExp (-poissonStirlingLog)) / x^j| ≤
          D / x^(K+1) ∧
      |(gammaStar x)⁻¹ -
        ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j poissonStirlingSeries / x^j| ≤
          E / x^(K+1) := by
  have hc : ContinuousOn poissonLogNormalizer (Ici 1) := by
    intro x hx
    have hx' := zero_lt_one.trans_le (mem_Ici.mp hx)
    have hg := (gamma_cont hx').log (Real.Gamma_pos_of_pos hx').ne'
    apply ContinuousAt.continuousWithinAt
    exact (hg.sub ((((continuousAt_id.sub continuousAt_const).mul (continuousAt_id.log hx'.ne')).sub
      continuousAt_id).add continuousAt_const)).neg
  have hb := GevreyOneAsymptotic.exp_zero _ _
    (GevreyOneAsymptotic.neg _ _ poissonLogNormalizer_gevrey_one) (by simp)
  obtain ⟨D, hD, hd⟩ := extend_fixed le_rfl hc.neg.rexp hb K
  obtain ⟨E, hE, he⟩ := extend_fixed le_rfl hc.rexp poissonNormalizer_gevrey_one K
  refine ⟨D, E, hD, hE, fun x hx => ?_⟩
  rw [gammaStar_eq x (zero_lt_one.trans_le hx)]
  refine ⟨hd x hx, ?_⟩
  rw [Real.exp_neg, inv_inv]
  exact he x hx

private theorem log_error (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |Real.log (Real.Gamma x) - (x - 1/2) * Real.log x + x - Real.log (2 * Real.pi)/2 -
        ∑ r ∈ Finset.Icc 1 K, (bernoulli (2*r) : ℝ) /
          ((2 * (r : ℝ)) * (2 * (r : ℝ) - 1) * x^(2*r-1))| ≤ C / x^(2*K+1) := by
  refine ⟨4 * 2 ^ (2 * K + 1) * ((2 * K + 1).factorial : ℝ), by positivity, fun x hx => ?_⟩
  have h := poissonLogNormalizer_uniform_error (2 * K) x hx
  rw [poissonStirlingLog_partial, poissonLogNormalizer, neg_sub_neg, abs_sub_comm] at h
  have he : (∑ r ∈ Finset.Icc 1 K, (bernoulli (2*r) : ℝ) /
        ((2 * (r : ℝ)) * (2 * (r : ℝ) - 1) * x^(2*r-1))) =
      ∑ r ∈ Finset.Icc 1 K, (bernoulli (2*r) : ℝ) /
        (((2*r : ℕ) : ℝ) * ((2*r-1 : ℕ) : ℝ) * x^(2*r-1)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have := (Finset.mem_Icc.mp hr).1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    rfl
  rw [he]
  convert h using 3
  ring

private theorem low_values :
    PowerSeries.coeff 0 (finiteExp (-poissonStirlingLog)) = 1 ∧
      PowerSeries.coeff 0 poissonStirlingSeries = 1 ∧
      PowerSeries.coeff 1 (finiteExp (-poissonStirlingLog)) = 1/12 ∧
      PowerSeries.coeff 1 poissonStirlingSeries = -1/12 ∧
      PowerSeries.coeff 2 (finiteExp (-poissonStirlingLog)) = 1/288 ∧
      PowerSeries.coeff 2 poissonStirlingSeries = 1/288 := by
  have h1 : PowerSeries.coeff 1 poissonStirlingLog = -1 / 12 := by
    norm_num [poissonStirlingLog, odd_one, bernoulli_two]
  have h2 : PowerSeries.coeff 2 poissonStirlingLog = 0 := poissonStirlingLog_even 1
  rw [poissonStirlingSeries, finiteExp_one, finiteExp_one, finiteExp_two _ (by simp),
    finiteExp_two _ (by simp), map_neg, map_neg, h1, h2]
  norm_num [PowerSeries.coeff_zero_eq_constantCoeff]

end FixedStirling

/-- The full fixed-order Stirling input, including Gamma star and arbitrary fixed shifts. -/
theorem fixed_order_stirling :
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |Real.log (Real.Gamma x)-(x-1/2)*Real.log x+x-Real.log (2*Real.pi)/2-
        ∑ r ∈ Finset.Icc 1 K, (bernoulli (2*r):ℝ)/
          ((2*(r:ℝ))*(2*(r:ℝ)-1)*x^(2*r-1))| ≤ C/x^(2*K+1)) ∧
    (∀ K : ℕ, ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ x : ℝ, 1 ≤ x →
      |gammaStar x-
        ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j (finiteExp (-poissonStirlingLog))/x^j| ≤
          D/x^(K+1) ∧
      |(gammaStar x)⁻¹-
        ∑ j ∈ Finset.range (K+1), PowerSeries.coeff j poissonStirlingSeries/x^j| ≤ E/x^(K+1)) ∧
    (PowerSeries.coeff 0 (finiteExp (-poissonStirlingLog)) = 1 ∧
      PowerSeries.coeff 0 poissonStirlingSeries = 1 ∧
      PowerSeries.coeff 1 (finiteExp (-poissonStirlingLog)) = 1/12 ∧
      PowerSeries.coeff 1 poissonStirlingSeries = -1/12 ∧
      PowerSeries.coeff 2 (finiteExp (-poissonStirlingLog)) = 1/288 ∧
      PowerSeries.coeff 2 poissonStirlingSeries = 1/288) ∧
    (∀ (a : ℝ) (K : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, max 1 (1-a) ≤ x →
      |Real.log (Real.Gamma (x+a))-(x+a-1/2)*Real.log x+x-Real.log (2*Real.pi)/2-
        ∑ m ∈ Finset.Icc 1 K, (-1:ℝ)^(m+1)*bernoulliPolynomialReal (m+1) a/
          ((m:ℝ)*(m+1)*x^m)| ≤ C/x^(K+1)) := by
  exact ⟨FixedStirling.log_error, FixedStirling.gammaStar_error,
    FixedStirling.low_values, FixedStirling.shifted_error⟩

/-- The divided series X/y; its reciprocal is the formal y/X. -/
def dividedFormalSeries {𝕜 : Type*} [CommSemiring 𝕜] (X : PowerSeries 𝕜) : PowerSeries 𝕜 :=
  PowerSeries.mk (fun n => PowerSeries.coeff (n+1) X)

section FormalCoefficientSubstitution

variable {𝕜 : Type*} [Field 𝕜]

private lemma subst_trunc_eq_sum {Q : 𝕜⟦X⟧} (hQ : HasSubst Q) (F : 𝕜⟦X⟧) (m : ℕ) :
    ((F.trunc m : Polynomial 𝕜) : 𝕜⟦X⟧).subst Q =
      ∑ i ∈ Finset.range m, C (PowerSeries.coeff i F) * Q ^ i := by
  rw [subst_coe hQ, Polynomial.aeval_def, eval₂_trunc_eq_sum_range]
  simp

private lemma formal_derivative_mul_X (G : 𝕜⟦X⟧) :
    d⁄dX (PowerSeries.X * G) = G + PowerSeries.X * d⁄dX G := by
  simp [Derivation.leibniz, smul_eq_mul, add_comm]

-- The weighted monomial has zero residue in positive degree by differentiating
-- the appropriate inverse power of the unit series.
private lemma coefficient_at_primitive [CharZero 𝕜] (G : 𝕜⟦X⟧)
    (hG0 : constantCoeff G = 1) (d : ℕ) :
    PowerSeries.coeff d (d⁄dX (PowerSeries.X * G) * G⁻¹ ^ (d + 1)) = if d = 0 then 1 else 0 := by
  have hInv : G * G⁻¹ = 1 := G.mul_inv_cancel (by rw [hG0]; exact one_ne_zero)
  cases d with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, constantCoeff_inv, hG0]
  | succ d =>
    have hred : G * G⁻¹ ^ (d + 1 + 1) = G⁻¹ ^ (d + 1) := by
      rw [pow_succ, ← mul_assoc, mul_comm G _, mul_assoc, hInv, mul_one]
    have hder : d⁄dX (G⁻¹ ^ (d + 1)) =
        -((d + 1 : ℕ) : 𝕜⟦X⟧) * (d⁄dX G * G⁻¹ ^ (d + 1 + 1)) := by
      rw [derivative_pow, Nat.add_sub_cancel, derivative_inv',
        show d + 1 + 1 = d + 2 by omega, pow_add]
      ring
    have hcoeff := congrArg (PowerSeries.coeff d) hder
    simp only [coeff_derivative, neg_mul, map_neg, coeff_natCast_mul] at hcoeff
    have hcancel : PowerSeries.coeff (d + 1) (G⁻¹ ^ (d + 1)) +
        PowerSeries.coeff d (d⁄dX G * G⁻¹ ^ (d + 1 + 1)) = 0 := by
      have hne : ((d + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      apply mul_left_cancel₀ hne
      rw [mul_add, mul_comm ((d + 1 : ℕ) : 𝕜) (PowerSeries.coeff (d + 1) (G⁻¹ ^ (d + 1)))]
      simp only [Nat.cast_add, Nat.cast_one] at hcoeff ⊢
      rw [hcoeff]
      ring
    rw [formal_derivative_mul_X, add_mul, hred, mul_assoc, map_add]
    rw [← pow_one (PowerSeries.X : 𝕜⟦X⟧), coeff_X_pow_mul _ 1 d]
    simpa only [Nat.succ_ne_zero, ite_false] using hcancel

private lemma weighted_coefficient_monomial [CharZero 𝕜] (G : 𝕜⟦X⟧)
    (hG0 : constantCoeff G = 1) {n i : ℕ} (hi : i ≤ n) :
    PowerSeries.coeff n ((PowerSeries.X * G)^i * (d⁄dX (PowerSeries.X * G) * G⁻¹^(n+1))) =
      if i = n then 1 else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left hi, Nat.add_sub_cancel_left]
  have hInv : G * G⁻¹ = 1 := G.mul_inv_cancel (by rw [hG0]; exact one_ne_zero)
  have hreduce : G^i * (d⁄dX (PowerSeries.X * G) * G⁻¹^(i+d+1)) =
      d⁄dX (PowerSeries.X * G) * G⁻¹^(d+1) := by
    rw [show i + d + 1 = i + (d + 1) by omega, pow_add]
    calc
      _ = (G * G⁻¹)^i * (d⁄dX (PowerSeries.X * G) * G⁻¹^(d+1)) := by rw [mul_pow]; ring
      _ = _ := by rw [hInv, one_pow, one_mul]
  rw [hreduce, coefficient_at_primitive G hG0]
  simp

private lemma weighted_coefficient_subst [CharZero 𝕜] {Q G : 𝕜⟦X⟧}
    (hQ : HasSubst Q) (hfactor : Q = PowerSeries.X * G) (hG0 : constantCoeff G = 1)
    (F : 𝕜⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((F.subst Q) * (d⁄dX Q * G⁻¹ ^ (n+1))) = PowerSeries.coeff n F := by
  let D := d⁄dX Q * G⁻¹ ^ (n+1)
  change PowerSeries.coeff n (F.subst Q * D) = PowerSeries.coeff n F
  let H := mk (fun i => PowerSeries.coeff (i + (n + 1)) F)
  -- Terms of degree larger than n vanish after substitution because Q is divisible by X.
  have hsplit : F.subst Q = Q^(n+1) * H.subst Q + (↑(F.trunc (n+1)) : 𝕜⟦X⟧).subst Q := by
    conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (n+1) F]
    rw [subst_add hQ, subst_mul hQ, subst_pow hQ, subst_X hQ]
  have hzero : PowerSeries.coeff n ((Q^(n+1) * H.subst Q) * D) = 0 := by
    rw [hfactor, mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul',
      ite_eq_right (Nat.not_succ_le_self n)]
  rw [hsplit, add_mul, map_add, hzero, zero_add, subst_trunc_eq_sum hQ]
  simp only [Finset.sum_mul, map_sum, mul_assoc, coeff_C_mul]
  have hmon (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      PowerSeries.coeff n (Q ^ i * D) = if i = n then 1 else 0 := by
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    unfold D
    rw [hfactor]
    exact weighted_coefficient_monomial G hG0 hi'
  rw [Finset.sum_eq_single n, hmon n (Finset.mem_range.mpr (Nat.lt_succ_self n)), ite_eq_left rfl,
    mul_one]
  · intro i hi hin
    rw [hmon i hi, ite_eq_right hin, mul_zero]
  · simp

end FormalCoefficientSubstitution

/-- Purely formal inversion: no analytic convergence is inferred here. -/
theorem formal_lagrange_inversion {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (X Y : PowerSeries 𝕜) (hX : PowerSeries.HasSubst X) (hY : PowerSeries.HasSubst Y)
    (hX0 : PowerSeries.constantCoeff X = 0) (hX1 : PowerSeries.coeff 1 X = 1)
    (hYX : Y.subst X = PowerSeries.X) (hXY : X.subst Y = PowerSeries.X)
    (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff k Y = (k:𝕜)⁻¹*
      PowerSeries.coeff (k-1) ((dividedFormalSeries X)⁻¹^k) := by
  let G := dividedFormalSeries X
  have hG0 : constantCoeff G = 1 := by
    simpa [G, dividedFormalSeries, ← coeff_zero_eq_constantCoeff_apply] using hX1
  have hfactor : X = PowerSeries.X * G := by
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, hX0]
    | succ n =>
      rw [← pow_one (PowerSeries.X : 𝕜⟦X⟧), coeff_X_pow_mul _ 1 n]
      simp [G, dividedFormalSeries]
  have hchain : (d⁄dX Y).subst X * d⁄dX X = 1 := by
    have hback : (d⁄dX X).subst Y * d⁄dX Y = 1 := by
      rw [← derivative_subst hY, hXY, derivative_X]
    have hs : PowerSeries.subst X (PowerSeries.subst Y (d⁄dX X)) = d⁄dX X := by
      rw [subst_comp_subst_apply hY hX, hYX]
      simp
    rw [mul_comm, ← hs, ← subst_mul hX, hback]
    simpa only [PowerSeries.coe_substAlgHom] using
      map_one (PowerSeries.substAlgHom (R := 𝕜) hX)
  have hn : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have he := weighted_coefficient_subst hX hfactor hG0 (d⁄dX Y) (k - 1)
  rw [← mul_assoc, hchain, one_mul, coeff_derivative, hn] at he
  change PowerSeries.coeff k Y = (k:𝕜)⁻¹ * PowerSeries.coeff (k-1) (G⁻¹ ^ k)
  have hcast : ((k - 1 : ℕ) : 𝕜) + 1 = (k : 𝕜) := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → 𝕜) hn
  rw [he, hcast, mul_comm (PowerSeries.coeff k Y), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

end WP.V5.Task2.HigherOrder
