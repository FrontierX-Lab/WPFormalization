import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactGaussianTest
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelMultiplierSymbol
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelFourierData

/-! The normalized compact Gaussian tests on the original Abel spectral multiplier. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff Topology
open WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.HuangContinuous WP.V5.Spectral.MultiplierExistence
open WP.V5.Spectral.MultiplierProperties

namespace WP.V5.Stage1.RegularizedHeat

private def normalizedHuangMultiplier (b : ℝ → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧ Function.Even b ∧
      (∀ x, 0 ≤ b x) ∧ (∫ x, b x) = 1) : HuangMultiplier := by
  have hConv : selfConvolution b = b ⋆[lsmul ℝ ℝ, volume] b := by
    funext x
    simp only [selfConvolution, convolution_def, lsmul_apply, smul_eq_mul]
  have hC : HasCompactSupport (selfConvolution b) := hConv ▸ hb.2.1.convolution _ hb.2.1
  let R := Classical.choose (hC.isBounded.subset_closedBall_lt 0 (0 : ℝ))
  have hR := Classical.choose_spec (hC.isBounded.subset_closedBall_lt 0 (0 : ℝ))
  have hi : Integrable b := hb.1.continuous.integrable_of_hasCompactSupport hb.2.1
  refine ⟨b,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,R,hR.1,?_,?_⟩
  · intro x hx
    have h := hR.2 (subset_closure hx)
    rw [mem_closedBall, Real.dist_eq, sub_zero] at h
    exact abs_le.mp h
  · rw [hConv, integral_convolution (lsmul ℝ ℝ) hi hi, hb.2.2.2.2]
    simp

private theorem full_complex_selfConvolution_square (b : HuangMultiplier) (z : ℂ) :
    b.f z = (∫ u : ℝ, (b.b₀ u : ℂ) * Complex.exp (-Complex.I*z*(u:ℂ)))^2 := by
  let G (x : ℝ) : ℂ := (b.b₀ x : ℂ) * Complex.exp (-Complex.I*z*(x:ℂ))
  have hG : Integrable G := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hb : Continuous b.b₀ := b.smooth.continuous
      unfold G
      fun_prop
    · exact (b.compactSupport.comp_left Complex.ofReal_zero).mul_right
  have hPoint (x : ℝ) : (b.h x : ℂ) * Complex.exp (-Complex.I*z*(x:ℂ)) =
      (G ⋆[lsmul ℂ ℂ,volume] G) x := by
    rw [convolution_def]
    simp only [lsmul_apply,smul_eq_mul]
    change (↑(∫ v : ℝ, b.b₀ v*b.b₀ (x-v)) : ℂ) * Complex.exp (-Complex.I*z*(x:ℂ)) = _
    rw [← integral_complex_ofReal, ← integral_mul_const]
    apply integral_congr_ae
    apply ae_of_all
    intro v
    simp only [G,Complex.ofReal_mul,Complex.ofReal_sub]
    let a := -Complex.I*z
    change (b.b₀ v : ℂ) * (b.b₀ (x-v) : ℂ) * Complex.exp (a*(x:ℂ)) =
      (b.b₀ v : ℂ) * Complex.exp (a*(v:ℂ)) *
        ((b.b₀ (x-v) : ℂ) * Complex.exp (a*((x:ℂ)-(v:ℂ))))
    rw [show a*(x:ℂ) = a*(v:ℂ)+a*((x:ℂ)-(v:ℂ)) by ring, Complex.exp_add]
    ring
  unfold HuangMultiplier.f
  simp_rw [hPoint]
  rw [integral_convolution (lsmul ℂ ℂ) hG hG]
  simp only [lsmul_apply, smul_eq_mul, pow_two]
  rfl

private theorem scaled_abel_fourier (b : HuangMultiplier) (c : ℝ) (z : ℂ) :
    (∫ x : ℝ, ((c*b.h x : ℝ):ℂ) * Complex.exp (-Complex.I*z*(x:ℂ))) =
      (c : ℂ) * b.f z := by
  unfold HuangMultiplier.f
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change ((c*b.h x : ℝ):ℂ) * Complex.exp (-Complex.I*z*(x:ℂ)) =
    (c:ℂ) * ((b.h x:ℂ) * Complex.exp (-Complex.I*z*(x:ℂ)))
  rw [Complex.ofReal_mul,mul_assoc]

private theorem huang_fourier_even (b : HuangMultiplier) (r : ℝ) :
    b.f (-(r:ℂ)) = b.f (r:ℂ) := by
  unfold HuangMultiplier.f
  rw [← integral_neg_eq_self
    (fun x : ℝ => (b.h x:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ))) volume]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (b.h x:ℂ) * Complex.exp (-Complex.I * -(r:ℂ) * (x:ℂ)) =
    (b.h (-x):ℂ) * Complex.exp (-Complex.I * (r:ℂ) * ((-x:ℝ):ℂ))
  rw [multiplier_h_even b x,Complex.ofReal_neg]
  congr 2
  ring

private theorem laplaceParameter_sq_real (ell : ℝ) :
    laplaceParameter ell ^ 2 = ((ell-1/4 : ℝ) : ℂ) := by
  by_cases h : 1/4 ≤ ell
  · rw [laplaceParameter_of_ge ell h,←Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr h)]
  · have hl : ell ≤ 1/4 := le_of_lt (not_le.mp h)
    rw [laplaceParameter_of_le ell hl,mul_pow,Complex.I_sq,←Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr hl)]
    push_cast
    ring

/-- The original compact tests share their Gaussian orbital and spectral limits and
their uniform real-frequency decay. -/
theorem exists_original_compact_gaussian_spectral_tests_and_nonneg (t : ℝ) (ht : 0 < t) :
    ∃ b : ℕ → ℝ → ℝ,
      let f (n : ℕ) (x : ℝ) := Real.exp (-t/4) * selfConvolution (b n) x
      let H (n : ℕ) := originalAbelFourierReal (f n)
      let q (n : ℕ) (ell : ℝ) := originalAbelEnergyMultiplier (f n) (max 0 ell)
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n) ∧ Function.Even (f n)) ∧
      (∀ x : ℝ, Tendsto (fun n => f n x) atTop
        (𝓝 (Real.exp (-t/4)*(Real.exp (-x^2/(4*t))/Real.sqrt (4*Real.pi*t))))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n x, f n x ≤ C*Real.exp (-x^2/(4*t))) ∧
      (∀ n, Continuous (q n) ∧ ∀ ell, 0 ≤ q n ell) ∧
      (∀ n r, q n (1/4+r^2) = H n r) ∧
      (∀ n, H n 0 = Real.exp (-t/4)) ∧
      (∀ ell : ℝ, 0 ≤ ell → Tendsto (fun n => q n ell) atTop (𝓝 (Real.exp (-t*ell)))) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n r, |r|^k*|H n r| ≤ C) ∧
      (∃ C : ℝ, ∀ n ell, 0 ≤ ell → ell ≤ 1/4 → q n ell ≤ C) ∧
      ∀ n x, 0 ≤ f n x := by
  obtain ⟨b,hb,hFourier,hOrb,⟨C,hC,hOrbBound⟩,hDecay⟩ :=
    exists_compact_gaussian_heat_tests_fourier_orbital_limits_and_decay t ht
  let B (n : ℕ) := normalizedHuangMultiplier (b n) (hb n)
  let c := Real.exp (-t/4)
  have hc : 0 < c := Real.exp_pos _
  let f (n : ℕ) (x : ℝ) := c*(B n).h x
  let H (n : ℕ) := originalAbelFourierReal (f n)
  let q (n : ℕ) (ell : ℝ) := originalAbelEnergyMultiplier (f n) (max 0 ell)
  have hf (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n) ∧ Function.Even (f n) :=
    ⟨contDiff_const.mul (multiplier_h_smooth (B n)), (multiplier_h_compact (B n)).mul_left,
      fun x => congrArg (c * ·) (multiplier_h_even (B n) x)⟩
  have hH (n : ℕ) (r : ℝ) : H n r = c*((B n).f (r:ℂ)).re := by
    unfold H originalAbelFourierReal f
    rw [scaled_abel_fourier,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hQ (n : ℕ) (ell : ℝ) :
      q n ell = c*((B n).f (laplaceParameter (max 0 ell))).re := by
    unfold q originalAbelEnergyMultiplier f
    rw [scaled_abel_fourier,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hQpos (n : ℕ) (ell : ℝ) : 0 ≤ q n ell := by
    rw [hQ]
    apply mul_nonneg hc.le
    let y := max 0 ell
    by_cases h : 1/4 ≤ y
    · rw [laplaceParameter_of_ge y h]
      exact f_real_nonneg (B n) _
    · rw [laplaceParameter_of_le y (le_of_lt (not_le.mp h)), imaginary_axis, Complex.ofReal_re]
      exact integral_nonneg fun x => mul_nonneg (multiplier_h_nonneg (B n) x) (Real.cosh_pos _).le
  have hQlim (ell : ℝ) (hell : 0 ≤ ell) :
      Tendsto (fun n => q n ell) atTop (𝓝 (Real.exp (-t*ell))) := by
    let z := laplaceParameter ell
    have h := ((Complex.continuous_re.tendsto _).comp ((hFourier z).pow 2)).const_mul c
    have hLimit : c*(Complex.exp (-(t:ℂ)/2*z^2)^2).re = Real.exp (-t*ell) := by
      rw [pow_two,← Complex.exp_add, show -(t:ℂ)/2*z^2+(-(t:ℂ)/2*z^2) = -(t:ℂ)*z^2 by ring]
      rw [show z^2 = ((ell-1/4:ℝ):ℂ) from laplaceParameter_sq_real ell]
      rw [← Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_exp,Complex.ofReal_re]
      change Real.exp (-t/4) * Real.exp (-t*(ell-1/4)) = _
      rw [←Real.exp_add]
      congr 1
      ring
    rw [← hLimit]
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change c*((∫ x : ℝ, (b n x:ℂ)*Complex.exp (-Complex.I*z*(x:ℂ)))^2).re =
      q n ell
    rw [hQ,max_eq_right hell,full_complex_selfConvolution_square]
    rfl
  refine ⟨b,hf,?_,?_,fun n => ⟨?_,hQpos n⟩,?_,?_,hQlim,?_,?_,?_⟩
  · intro x
    change Tendsto (fun n => c*(∫ v, b n v*b n (x-v))) atTop
      (𝓝 (c*(Real.exp (-x^2/(4*t))/Real.sqrt (4*Real.pi*t))))
    exact (hOrb x).const_mul c
  · refine ⟨c*C,mul_pos hc hC,fun n x => ?_⟩
    change c*(∫ v, b n v*b n (x-v)) ≤ (c*C)*Real.exp (-x^2/(4*t))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hOrbBound n x) hc.le
  · change Continuous (q n)
    exact (originalAbelEnergyMultiplier_continuous (f n) (hf n).1.continuous (hf n).2.1).comp
      (continuous_const.max continuous_id)
  · intro n r
    change q n (1/4+r^2) = H n r
    rw [hQ,hH,max_eq_right (by positivity),laplaceParameter_of_ge _ (by linarith [sq_nonneg r]),
      show (1/4+r^2:ℝ)-1/4 = r^2 by ring, Real.sqrt_sq_eq_abs]
    by_cases h : 0 ≤ r
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),Complex.ofReal_neg,huang_fourier_even]
  · intro n
    change H n 0 = c
    rw [hH,full_complex_selfConvolution_square]
    have hMass : (∫ x : ℝ, ((B n).b₀ x : ℂ) * Complex.exp (-Complex.I*(0:ℂ)*(x:ℂ))) = 1 := by
      simp only [mul_zero,zero_mul,Complex.exp_zero,mul_one,integral_complex_ofReal]
      exact_mod_cast (hb n).2.2.2.2
    rw [Complex.ofReal_zero,hMass,one_pow,Complex.one_re,mul_one]
  · intro k
    obtain ⟨D,hD,hDK⟩ := hDecay k
    obtain ⟨E,hE,hE0⟩ := hDecay 0
    refine ⟨c*(D*E),mul_nonneg hc.le (mul_nonneg hD hE),fun n r => ?_⟩
    let W := ∫ x : ℝ, (b n x : ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ))
    have h0 : ‖W‖ ≤ E := by simpa only [W,pow_zero,one_mul] using hE0 n r
    have hk : |r|^k*‖W‖ ≤ D := by simpa only [W,Real.norm_eq_abs] using hDK n r
    have hHr : H n r = c*(W^2).re := by rw [hH,full_complex_selfConvolution_square]; rfl
    change |r|^k*|H n r| ≤ c*(D*E)
    rw [hHr,abs_mul,abs_of_nonneg hc.le,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc.le
    calc
      _ ≤ |r|^k * ‖W^2‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ = (|r|^k*‖W‖)*‖W‖ := by rw [norm_pow,pow_two,mul_assoc]
      _ ≤ D*E := mul_le_mul hk h0 (norm_nonneg _) hD
  · obtain ⟨A,hA⟩ := (hQlim 0 le_rfl).bddAbove_range
    refine ⟨A,fun n ell hn hEll => ?_⟩
    change q n ell ≤ A
    have hmono : q n ell ≤ q n 0 := by
      rw [hQ,hQ,max_eq_right hn,max_self,laplaceParameter_of_le ell hEll,
        laplaceParameter_of_le 0 (by norm_num),imaginary_axis,imaginary_axis,
        Complex.ofReal_re,Complex.ofReal_re]
      apply mul_le_mul_of_nonneg_left _ hc.le
      have hs : Real.sqrt (1/4-ell) ≤ Real.sqrt (1/4-0) := Real.sqrt_le_sqrt (sub_le_sub_left hn _)
      apply integral_mono (integrable_h_cosh (B n) _) (integrable_h_cosh (B n) _)
      intro x
      exact mul_le_mul_of_nonneg_left
        (cosh_parameter_le (Real.sqrt_nonneg _) hs x) (multiplier_h_nonneg (B n) x)
    exact hmono.trans (hA ⟨n,rfl⟩)
  · exact fun n x => mul_nonneg hc.le (multiplier_h_nonneg (B n) x)

/-- The compact Gaussian spectral tests with both original orbital estimates. -/
theorem exists_original_compact_gaussian_spectral_tests (t : ℝ) (ht : 0 < t) :
    ∃ b : ℕ → ℝ → ℝ,
      let f (n : ℕ) (x : ℝ) := Real.exp (-t/4) * selfConvolution (b n) x
      let H (n : ℕ) := originalAbelFourierReal (f n)
      let q (n : ℕ) (ell : ℝ) := originalAbelEnergyMultiplier (f n) (max 0 ell)
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n) ∧ Function.Even (f n)) ∧
      (∀ x : ℝ, Tendsto (fun n => f n x) atTop
        (𝓝 (Real.exp (-t/4)*(Real.exp (-x^2/(4*t))/Real.sqrt (4*Real.pi*t))))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n x, f n x ≤ C*Real.exp (-x^2/(4*t))) ∧
      (∀ n, Continuous (q n) ∧ ∀ ell, 0 ≤ q n ell) ∧
      (∀ n r, q n (1/4+r^2) = H n r) ∧
      (∀ n, H n 0 = Real.exp (-t/4)) ∧
      (∀ ell : ℝ, 0 ≤ ell → Tendsto (fun n => q n ell) atTop (𝓝 (Real.exp (-t*ell)))) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n r, |r|^k*|H n r| ≤ C) ∧
      ∃ C : ℝ, ∀ n ell, 0 ≤ ell → ell ≤ 1/4 → q n ell ≤ C := by
  obtain ⟨b,hf,hOrb,hOrbBound,hQ,hLink,hZero,hHeat,hDecay,hLow,_⟩ :=
    exists_original_compact_gaussian_spectral_tests_and_nonneg t ht
  exact ⟨b,hf,hOrb,hOrbBound,hQ,hLink,hZero,hHeat,hDecay,hLow⟩

end WP.V5.Stage1.RegularizedHeat
