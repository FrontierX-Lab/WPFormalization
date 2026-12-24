import Papers.WP.Proof.Spectral.Huang.AmbientSource.ResolventScalar

/-! The literal multiplier of any compact even Abel test extends through
the infinite-energy endpoint of the original shifted resolvent. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology FourierTransform
open WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.MultiplierProperties
open WP.V5.Spectral.HuangContinuous

namespace WP.V5.Stage1.RegularizedHeat

/-- Real Laplace energy evaluation of the literal Fourier transform of an
Abel test, using the actual real or complementary spectral parameter. -/
def originalAbelEnergyMultiplier (f : ℝ → ℝ) (ell : ℝ) : ℝ :=
  (∫ u : ℝ, (f u : ℂ) * Complex.exp (-Complex.I*laplaceParameter ell*(u:ℂ))).re

theorem originalAbelEnergyMultiplier_continuous
    (f : ℝ → ℝ) (hC : Continuous f) (hS : HasCompactSupport f) :
    Continuous (originalAbelEnergyMultiplier f) := by
  have hParam : Continuous laplaceParameter := by unfold laplaceParameter; fun_prop
  have hF : Continuous (fun z : ℂ =>
      ∫ u : ℝ, (f u : ℂ) * Complex.exp (-Complex.I*z*(u:ℂ))) := by
    rw [←continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k := tsupport f) hS
    · have h : Continuous (fun p : ℂ × ℝ =>
          (f p.2 : ℂ) * Complex.exp (-Complex.I*p.1*(p.2:ℂ))) := by
        fun_prop
      exact h.continuousOn
    · intro z u _ hu
      rw [image_eq_zero_of_notMem_tsupport hu, Complex.ofReal_zero,zero_mul]
  exact Complex.continuous_re.comp (hF.comp hParam)

private theorem original_abel_frequency_atTop :
    Tendsto (fun ell : ℝ => Real.sqrt (ell-1/4)/(2*Real.pi)) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  have hP : 0 < 2*Real.pi := by positivity
  filter_upwards [eventually_ge_atTop ((max t 0 * (2*Real.pi))^2+1/4)] with ell hEll
  apply (le_div_iff₀ hP).mpr
  apply (mul_le_mul_of_nonneg_right (le_max_left t (0:ℝ)) hP.le).trans
  have hn : 0 ≤ max t 0 * (2*Real.pi) := mul_nonneg (le_max_right t 0) hP.le
  apply (sq_le_sq₀ hn (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by linarith [sq_nonneg (max t 0*(2*Real.pi))] : 0 ≤ ell-1/4)]
  linarith

/-- The literal transform tends to zero at infinite real energy by the
Riemann--Lebesgue lemma. -/
theorem originalAbelEnergyMultiplier_atTop (f : ℝ → ℝ) :
    Tendsto (originalAbelEnergyMultiplier f) atTop (𝓝 0) := by
  have hFreq := original_abel_frequency_atTop.mono_right
    (atTop_le_cocompact : (atTop : Filter ℝ) ≤ cocompact ℝ)
  have hF := (Real.zero_at_infty_fourier (fun u : ℝ => (f u : ℂ))).comp hFreq
  have hRe : Tendsto (fun z : ℂ => z.re) (𝓝 0) (𝓝 0) := by
    change Tendsto Complex.re (𝓝 (0:ℂ)) (𝓝 ((0:ℂ).re))
    exact Complex.continuous_re.continuousAt.tendsto
  refine (hRe.comp hF).congr' ?_
  filter_upwards [eventually_ge_atTop (1/4:ℝ)] with x hx
  unfold originalAbelEnergyMultiplier
  rw [laplaceParameter_of_ge x hx]
  change (𝓕 (fun u : ℝ => (f u : ℂ)) (Real.sqrt (x-1/4)/(2*Real.pi))).re = _
  rw [←unscaled_eq_fourier]

/-- The shifted inverse uses the genuine endpoint extension of this
literal Fourier multiplier. -/
def originalAbelResolventSymbol (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then originalAbelEnergyMultiplier f (x⁻¹-1) else 0

theorem originalAbelResolventSymbol_continuous (f : ℝ → ℝ) (hC : Continuous f) (hS : HasCompactSupport f) :
    Continuous (originalAbelResolventSymbol f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hPos : 0 < x
  · have hArg : ContinuousAt (fun y : ℝ => y⁻¹-1) x :=
      (continuousAt_inv₀ hPos.ne').sub continuousAt_const
    have hCont := (originalAbelEnergyMultiplier_continuous f hC hS).continuousAt.comp hArg
    apply hCont.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hPos] with y hy
    exact ite_eq_left (show 0 < y from hy)
  by_cases hNeg : x < 0
  · have hC : ContinuousAt (fun _ : ℝ => (0:ℝ)) x := continuousAt_const
    apply hC.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hNeg] with y hy
    exact ite_eq_right (not_lt.mpr (show y < 0 from hy).le)
  have h0 : x = 0 := le_antisymm (not_lt.mp hPos) (not_lt.mp hNeg)
  subst x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hEventually := (originalAbelEnergyMultiplier_atTop f).eventually (Metric.ball_mem_nhds (0:ℝ) hε)
  obtain ⟨r,hr⟩ := eventually_atTop.1 hEventually
  let d := max r 0 + 2
  have hd : 0 < d := by dsimp [d]; linarith [le_max_right r (0:ℝ)]
  refine ⟨d⁻¹,inv_pos.mpr hd,?_⟩
  intro x hx
  rw [show originalAbelResolventSymbol f 0 = 0 by simp [originalAbelResolventSymbol]]
  by_cases h : 0 < x
  · rw [originalAbelResolventSymbol,ite_eq_left h]
    have hx' : x < d⁻¹ := by simpa [Real.dist_eq,abs_of_pos h] using hx
    have hdlt : d < x⁻¹ := by
      have h' := (inv_lt_inv₀ (inv_pos.mpr hd) h).mpr hx'
      simpa using h'
    have hh : r ≤ x⁻¹-1 := by dsimp [d] at hdlt; linarith [le_max_left r (0:ℝ)]
    exact hr _ hh
  · simp [originalAbelResolventSymbol,h,hε]

end WP.V5.Stage1.RegularizedHeat
