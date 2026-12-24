import Papers.WP.Proof.Spectral.RegularizedHeatSource.GaussianCutoffFourierDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Smooth compact positive test functions approximate the normalized
Gaussian in the literal complex Fourier convention used by the trace. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat

private def smoothGaussianCutoff (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ)+1)^2-x^2)

private theorem smoothGaussianCutoff_eventually_one (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, smoothGaussianCutoff n x = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Real.smoothTransition.one_of_one_le
  have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h := pow_le_pow_left₀ (abs_nonneg x) (hN.trans hn') 2
  rw [sq_abs] at h
  nlinarith only [h,Nat.cast_nonneg (α := ℝ) n]

private theorem tendsto_integral_smoothGaussianCutoff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : ℝ → V)
    (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ x, smoothGaussianCutoff n x • f x) atTop (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · intro n
    have hC : Continuous (smoothGaussianCutoff n) := by unfold smoothGaussianCutoff; fun_prop
    exact hC.aestronglyMeasurable.smul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    exact ae_of_all _ fun x => by
      have hN : 0 ≤ smoothGaussianCutoff n x := Real.smoothTransition.nonneg _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hN]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [smoothGaussianCutoff_eventually_one x] with n hn
    rw [hn,one_smul]

-- Use the original normed-field instance for the complex convergence statements.
attribute [-instance] instCommCStarAlgebraComplex in
/-- These ordinary compact Huang bumps give the half-time multiplier on
the complex frequency plane. Their self-convolutions approach the
unshifted heat Gaussian and are dominated by the same Gaussian profile. -/
theorem exists_compact_gaussian_heat_tests_fourier_orbital_limits_and_decay (t : ℝ) (ht : 0 < t) :
    ∃ b : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (b n) ∧ HasCompactSupport (b n) ∧ Function.Even (b n) ∧
        (∀ x, 0 ≤ b n x) ∧ (∫ x, b n x) = 1) ∧
      (∀ r : ℂ, Tendsto (fun n => ∫ x : ℝ, (b n x : ℂ) * Complex.exp (-Complex.I*r*x))
        atTop (𝓝 (Complex.exp (-(t : ℂ)/2*r^2)))) ∧
      (∀ u : ℝ, Tendsto (fun n => ∫ x, b n x*b n (u-x)) atTop
        (𝓝 (Real.exp (-u^2/(4*t))/Real.sqrt (4*Real.pi*t)))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n u, (∫ x, b n x*b n (u-x)) ≤ C*Real.exp (-u^2/(4*t))) ∧
      ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ n (r : ℝ),
        ‖r‖^k * ‖∫ x : ℝ, (b n x : ℂ) * Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ))‖ ≤ D := by
  let q := (2*t)⁻¹
  have hq : 0 < q := by positivity
  let g (x : ℝ) := Real.exp (-q*x^2)
  let f (n : ℕ) (x : ℝ) := smoothGaussianCutoff n x * g x
  let m (n : ℕ) := ∫ x, f n x
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := by unfold f smoothGaussianCutoff g; fun_prop
  have hc (n : ℕ) : HasCompactSupport (f n) := by
    apply (isCompact_closedBall (0 : ℝ) ((n : ℝ)+1)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    by_contra! h
    have hSq := pow_lt_pow_left₀ h (by positivity : 0 ≤ (n : ℝ)+1) (by decide : (2 : ℕ) ≠ 0)
    rw [sq_abs] at hSq
    have h0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hSq.le)
    exact hx (show f n x = 0 by simp [f,smoothGaussianCutoff,h0])
  have hn (n : ℕ) : 0 ≤ f n := fun x => mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le
  have hm (n : ℕ) : 0 < m n := by
    apply (hf n).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hc n) (hn n) (x := 0)
    have h1 : 1 ≤ ((n : ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    simp [f,g,smoothGaussianCutoff,Real.smoothTransition.one_of_one_le h1]
  let b (n : ℕ) (x : ℝ) := (m n)⁻¹*f n x
  have hb (n : ℕ) : HasCompactSupport (b n) := by
    change HasCompactSupport ((fun _ : ℝ => (m n)⁻¹) * f n)
    exact (hc n).mul_left
  have hG : Tendsto m atTop (𝓝 (∫ x, g x)) :=
    tendsto_integral_smoothGaussianCutoff g (integrable_exp_neg_mul_sq hq)
  have hN : (∫ x, g x) = Real.sqrt (Real.pi/q) := integral_gaussian q
  have hM : 0 < Real.sqrt (Real.pi/q) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hq)
  rw [hN] at hG
  have hFle (n : ℕ) (x : ℝ) : f n x ≤ g x :=
    mul_le_of_le_one_left (Real.exp_pos _).le (Real.smoothTransition.le_one _)
  have hGle (x : ℝ) : g x ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (sq_nonneg x))
  have hGcont : Continuous g := by unfold g; fun_prop
  have hGint : Integrable g := integrable_exp_neg_mul_sq hq
  have hPairCont (n : ℕ) (u : ℝ) : Continuous (fun x => f n x*f n (u-x)) :=
    (hf n).continuous.mul ((hf n).continuous.comp (continuous_const.sub continuous_id))
  have hPairInt (n : ℕ) (u : ℝ) : Integrable (fun x => f n x*f n (u-x)) :=
    (hPairCont n u).integrable_of_hasCompactSupport (hc n).mul_right
  have hGpair_le (u x : ℝ) : g x*g (u-x) ≤ g x :=
    mul_le_of_le_one_right (Real.exp_pos _).le (hGle (u-x))
  have hGpair (u : ℝ) : Integrable (fun x => g x*g (u-x)) := by
    apply hGint.mono' (hGcont.mul (hGcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖g x*g (u-x)‖ ≤ g x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact hGpair_le u x
  have hPairLe (n : ℕ) (u x : ℝ) : f n x*f n (u-x) ≤ g x*g (u-x) :=
    mul_le_mul (hFle n x) (hFle n (u-x)) (hn n _) (Real.exp_pos _).le
  have hGauss (u : ℝ) : (∫ x, g x*g (u-x)) =
      Real.sqrt (Real.pi/(2*q))*Real.exp (-u^2/(4*t)) := by
    have hEq : (fun x => g x*g (u-x)) = fun x =>
        Real.exp (-u^2/(4*t))*Real.exp (-(2*q)*(x+(-u/2))^2) := by
      funext x
      change Real.exp (-q*x^2)*Real.exp (-q*(u-x)^2) = _
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      dsimp [q]
      field_simp [ht.ne']
      ring
    have hShift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x : ℝ => Real.exp (-(2*q)*x^2)) (-u/2)
    rw [hEq,integral_const_mul,hShift,integral_gaussian,mul_comm]
  have hCoeff : (Real.sqrt (Real.pi/q))⁻¹^2*Real.sqrt (Real.pi/(2*q)) =
      (Real.sqrt (4*Real.pi*t))⁻¹ := by
    let d := Real.pi/q
    have hd : 0 < d := div_pos Real.pi_pos hq
    have hD : 4*Real.pi*t = 2*d := by
      dsimp [d,q]
      field_simp [ht.ne']
      ring
    have hd₂ : Real.pi/(2*q) = d/2 := by dsimp [d]; rw [div_div,mul_comm q]
    rw [hD,hd₂,inv_pow,Real.sq_sqrt hd.le]
    have hp : Real.sqrt (d/2)*Real.sqrt (2*d) = d := by
      rw [← Real.sqrt_mul (by positivity),show d/2*(2*d) = d^2 by ring,Real.sqrt_sq hd.le]
    apply (mul_right_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2*d)).ne')
    rw [mul_assoc,hp,inv_mul_cancel₀ hd.ne',inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  have hmMin (n : ℕ) : m 0 ≤ m n := by
    apply integral_mono ((hf 0).continuous.integrable_of_hasCompactSupport (hc 0))
      ((hf n).continuous.integrable_of_hasCompactSupport (hc n))
    intro x
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.smoothTransition.monotone
    have hN₁ : 1 ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact sub_le_sub_right (by simpa only [Nat.cast_zero,zero_add,one_pow]
      using (one_le_pow₀ (n := 2) hN₁)) _
  have hRaw (n : ℕ) (u : ℝ) :
      (∫ x, b n x*b n (u-x)) = (m n)⁻¹^2*(∫ x, f n x*f n (u-x)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change (m n)⁻¹*f n x*((m n)⁻¹*f n (u-x)) = (m n)⁻¹^2*(f n x*f n (u-x))
    ring
  refine ⟨b,fun n => ⟨contDiff_const.mul (hf n),hb n,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro x
    simp [b,f,g,smoothGaussianCutoff]
  · exact fun x => mul_nonneg (inv_nonneg.mpr (hm n).le) (hn n x)
  · unfold b m
    rw [integral_const_mul,inv_mul_cancel₀ (hm n).ne']
  · intro r
    let w (x : ℝ) := (g x : ℂ)*Complex.exp (-Complex.I*r*x)
    have hqC : 0 < ((q : ℝ) : ℂ).re := by simpa using hq
    have hw : Integrable w := by
      have h := integrable_cexp_quadratic hqC (-Complex.I*r) 0
      simpa only [w,g,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,
        ← Complex.exp_add,add_zero] using h
    have hW := tendsto_integral_smoothGaussianCutoff w hw
    have hMG := (Complex.continuous_ofReal.tendsto _).comp (hG.inv₀ hM.ne')
    have hlim := hMG.mul hW
    have hEq (n : ℕ) : (∫ x : ℝ, (b n x : ℂ) * Complex.exp (-Complex.I*r*x)) =
        ((m n)⁻¹ : ℝ) * (∫ x, smoothGaussianCutoff n x • w x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp [b,f,w,Complex.real_smul,mul_assoc]
    simp_rw [hEq]
    have hLimit : ((Real.sqrt (Real.pi/q))⁻¹ : ℝ) * (∫ x, w x) =
        Complex.exp (-(t : ℂ)/2*r^2) := by
      have hF := fourierIntegral_gaussian hqC (-r)
      rw [neg_sq] at hF
      have hI : (∫ x, w x) =
          ((Real.pi : ℂ)/(q : ℂ))^(1/2 : ℂ)*Complex.exp (-r^2/(4*(q : ℂ))) := by
        rw [← hF]
        apply integral_congr_ae
        apply ae_of_all
        intro x
        simp only [w,g,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
        rw [← Complex.exp_add,← Complex.exp_add]
        congr 1
        ring
      rw [hI]
      have hRoot : ((Real.pi : ℂ)/(q : ℂ))^(1/2 : ℂ) = (Real.sqrt (Real.pi/q) : ℂ) := by
        rw [Real.sqrt_eq_rpow]
        simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
          (Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hq.le) (1/2 : ℝ)).symm
      have hExp : -r^2/(4*(q : ℂ)) = -(t : ℂ)/2*r^2 := by
        push_cast [q]
        field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
        ring
      rw [hRoot,hExp,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hM.ne',
        Complex.ofReal_one,one_mul]
    rw [← hLimit]
    simpa only [Function.comp_apply] using hlim
  · intro u
    have hPair : Tendsto (fun n => ∫ x, f n x*f n (u-x)) atTop (𝓝 (∫ x, g x*g (u-x))) := by
      apply tendsto_integral_of_dominated_convergence g
      · exact fun n => (hPairCont n u).aestronglyMeasurable
      · exact hGint
      · intro n
        apply ae_of_all
        intro x
        rw [Real.norm_of_nonneg (mul_nonneg (hn n _) (hn n _))]
        exact (hPairLe n u x).trans (hGpair_le u x)
      · apply ae_of_all
        intro x
        apply tendsto_const_nhds.congr'
        filter_upwards [smoothGaussianCutoff_eventually_one x,
          smoothGaussianCutoff_eventually_one (u-x)] with n hx hu
        simp [f,hx,hu]
    have hT := ((hG.inv₀ hM.ne').pow 2).mul hPair
    have hLimit : (Real.sqrt (Real.pi/q))⁻¹^2*(∫ x, g x*g (u-x)) =
        Real.exp (-u^2/(4*t))/Real.sqrt (4*Real.pi*t) := by
      rw [hGauss,← mul_assoc,hCoeff]
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    rw [← hLimit]
    simpa only [hRaw] using hT
  · have hC : 0 < (m 0)⁻¹^2*Real.sqrt (Real.pi/(2*q)) :=
      mul_pos (pow_pos (inv_pos.mpr (hm 0)) 2)
        (Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity)))
    refine ⟨_,hC,fun n u => ?_⟩
    have hmSq : (m n)⁻¹^2 ≤ (m 0)⁻¹^2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hm n).le) (inv_anti₀ (hm 0) (hmMin n)) 2
    have hPairBound := integral_mono (hPairInt n u) (hGpair u) (hPairLe n u)
    have hPos : 0 ≤ ∫ x, f n x*f n (u-x) := integral_nonneg fun x => mul_nonneg (hn n _) (hn n _)
    rw [hRaw,mul_assoc,← hGauss]
    exact mul_le_mul hmSq hPairBound hPos (sq_nonneg _)
  · intro k
    obtain ⟨D,hD,hFourier⟩ := gaussianCutoff_fourier_pow_bound hq k
    refine ⟨(m 0)⁻¹ * D,mul_nonneg (inv_nonneg.mpr (hm 0).le) hD,fun n r => ?_⟩
    let W := ∫ x : ℝ, (f n x : ℂ) * Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ))
    have hFourierScale : (∫ x : ℝ, (b n x : ℂ) *
        Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ))) = ((m n)⁻¹ : ℝ) * W := by
      unfold W
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp only [b, Complex.ofReal_mul, mul_assoc]
    have hFn : ‖r‖^k * ‖W‖ ≤ D := by
      simpa only [W,f,g,smoothGaussianCutoff] using hFourier (((n : ℝ)+1)^2) r
    rw [hFourierScale,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (hm n).le),
      mul_left_comm]
    exact mul_le_mul (inv_anti₀ (hm 0) (hmMin n)) hFn (by positivity)
      (inv_nonneg.mpr (hm 0).le)

attribute [-instance] instCommCStarAlgebraComplex in
/-- The compact Gaussian tests with their Fourier and orbital limits. -/
theorem exists_compact_gaussian_heat_tests_fourier_orbital_limits (t : ℝ) (ht : 0 < t) :
    ∃ b : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (b n) ∧ HasCompactSupport (b n) ∧ Function.Even (b n) ∧
        (∀ x, 0 ≤ b n x) ∧ (∫ x, b n x) = 1) ∧
      (∀ r : ℂ, Tendsto (fun n => ∫ x : ℝ, (b n x : ℂ) * Complex.exp (-Complex.I*r*x))
        atTop (𝓝 (Complex.exp (-(t : ℂ)/2*r^2)))) ∧
      (∀ u : ℝ, Tendsto (fun n => ∫ x, b n x*b n (u-x)) atTop
        (𝓝 (Real.exp (-u^2/(4*t))/Real.sqrt (4*Real.pi*t)))) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n u, (∫ x, b n x*b n (u-x)) ≤ C*Real.exp (-u^2/(4*t)) := by
  obtain ⟨b,hb,hF,hO,hBound,_⟩ :=
    exists_compact_gaussian_heat_tests_fourier_orbital_limits_and_decay t ht
  exact ⟨b,hb,hF,hO,hBound⟩

attribute [-instance] instCommCStarAlgebraComplex in
/-- The original compact bumps converge to the half-time multiplier at
every complex frequency. -/
theorem exists_compact_gaussian_half_heat_tests (t : ℝ) (ht : 0 < t) :
    ∃ b : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (b n) ∧ HasCompactSupport (b n) ∧ Function.Even (b n) ∧
        (∀ x, 0 ≤ b n x) ∧ (∫ x, b n x) = 1) ∧
      ∀ r : ℂ, Tendsto (fun n => ∫ x : ℝ, (b n x : ℂ) * Complex.exp (-Complex.I*r*x))
        atTop (𝓝 (Complex.exp (-(t : ℂ)/2*r^2))) := by
  obtain ⟨b,hb,hF,_,_⟩ := exists_compact_gaussian_heat_tests_fourier_orbital_limits t ht
  exact ⟨b,hb,hF⟩

end WP.V5.Stage1.RegularizedHeat
