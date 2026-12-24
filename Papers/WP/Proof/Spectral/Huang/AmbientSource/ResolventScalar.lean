import Papers.WP.Proof.Spectral.ActualMovingTests.PositiveCoordinate
import Papers.WP.Proof.Spectral.MultiplierProperties.RealFourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology FourierTransform
open WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ActualMovingTests WP.V5.Spectral.MultiplierProperties
namespace WP.V5.Spectral.HuangContinuous

/-- The printed real or imaginary spectral coordinate, continuous at the
quarter threshold by the zero extension of the two square roots. -/
def laplaceParameter (ell : ℝ) : ℂ :=
  (Real.sqrt (ell-1/4) : ℂ) + Complex.I*(Real.sqrt (1/4-ell) : ℂ)

theorem laplaceParameter_of_le (ell : ℝ) (h : ell ≤ 1/4) :
    laplaceParameter ell = Complex.I*(Real.sqrt (1/4-ell) : ℂ) := by
  simp only [laplaceParameter,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h),
    Complex.ofReal_zero,zero_add]

theorem laplaceParameter_of_ge (ell : ℝ) (h : 1/4 ≤ ell) :
    laplaceParameter ell = (Real.sqrt (ell-1/4) : ℂ) := by
  simp only [laplaceParameter,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h),
    Complex.ofReal_zero,mul_zero,add_zero]

def laplaceValue (b : HuangMultiplier) (ell : ℝ) : ℝ :=
  (b.f (laplaceParameter ell)).re

theorem laplaceValue_continuous (b : HuangMultiplier) : Continuous (laplaceValue b) := by
  have hParam : Continuous laplaceParameter := by unfold laplaceParameter; fun_prop
  have hF : Continuous b.f := by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k := Icc (-b.L) b.L) isCompact_Icc
    · have h : Continuous (fun p : ℂ × ℝ => (b.h p.2 : ℂ) *
          Complex.exp (-Complex.I*p.1*(p.2 : ℂ))) := by
        have hb : Continuous b.h := continuous_h b
        fun_prop
      exact h.continuousOn
    · intro z u _ hu
      have hz : b.h u = 0 := by
        by_contra hn
        exact hu (b.support_h hn)
      simp [hz]
  exact Complex.continuous_re.comp (hF.comp hParam)

theorem laplaceValue_zero (b : HuangMultiplier) : laplaceValue b 0 = b.endpoint := by
  rw [laplaceValue,laplaceParameter_of_le 0 (by norm_num)]
  simpa only [sub_zero,coordinate_fourier,Complex.ofReal_re] using coordinate_quarter b

theorem laplaceValue_range (b : HuangMultiplier) (ell : ℝ) (he : 0 ≤ ell) :
    laplaceValue b ell ∈ Icc 0 b.endpoint ∧
    (1/4 ≤ ell → laplaceValue b ell ∈ Icc 0 1) := by
  have hReal (he' : 1/4 ≤ ell) : laplaceValue b ell ∈ Icc 0 1 := by
    rw [laplaceValue,laplaceParameter_of_ge ell he']
    exact ⟨(real_axis b _).2.1,(real_axis b _).2.2⟩
  refine ⟨?_,hReal⟩
  by_cases ht : 1/4 ≤ ell
  · exact ⟨(hReal ht).1,(hReal ht).2.trans (endpoint_gt_one b).le⟩
  · rw [laplaceValue,laplaceParameter_of_le ell (not_le.mp ht).le,coordinate_fourier,Complex.ofReal_re]
    have h := coordinate_mapsTo b (show 1/4-ell ∈ Icc 0 (1/4) from
      ⟨sub_nonneg.mpr (not_le.mp ht).le,by linarith⟩)
    exact ⟨zero_le_one.trans h.1,h.2⟩

private theorem frequency_atTop :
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

theorem laplaceValue_atTop (b : HuangMultiplier) : Tendsto (laplaceValue b) atTop (𝓝 0) := by
  have hFreq := frequency_atTop.mono_right (atTop_le_cocompact : (atTop : Filter ℝ) ≤ cocompact ℝ)
  have hF := (Real.zero_at_infty_fourier (fun u : ℝ => (b.h u : ℂ))).comp hFreq
  have hRe : Tendsto (fun z : ℂ => z.re) (𝓝 0) (𝓝 0) := by
    change Tendsto Complex.re (𝓝 (0:ℂ)) (𝓝 ((0:ℂ).re))
    exact Complex.continuous_re.continuousAt.tendsto
  refine (hRe.comp hF).congr' ?_
  filter_upwards [eventually_ge_atTop (1/4:ℝ)] with x hx
  unfold laplaceValue
  rw [laplaceParameter_of_ge x hx]
  change (𝓕 (fun u : ℝ => (b.h u : ℂ)) (Real.sqrt (x-1/4)/(2*Real.pi))).re = _
  rw [← unscaled_eq_fourier]
  rfl

/-- The literal multiplier on the compact real spectrum of the negative
resolvent, with value zero at its possible zero-spectrum point. -/
def resolventValue (b : HuangMultiplier) (x : ℝ) : ℝ :=
  if 0 < x then laplaceValue b (x⁻¹-1) else 0

theorem resolventValue_continuous (b : HuangMultiplier) : Continuous (resolventValue b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hPos : 0 < x
  · have hArg : ContinuousAt (fun y : ℝ => y⁻¹-1) x :=
      (continuousAt_inv₀ hPos.ne').sub continuousAt_const
    have hCont := (laplaceValue_continuous b).continuousAt.comp hArg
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
  have hEventually := (laplaceValue_atTop b).eventually (Metric.ball_mem_nhds (0:ℝ) hε)
  obtain ⟨r,hr⟩ := eventually_atTop.1 hEventually
  let d := max r 0 + 2
  have hd : 0 < d := by dsimp [d]; linarith [le_max_right r (0:ℝ)]
  refine ⟨d⁻¹,inv_pos.mpr hd,?_⟩
  intro x hx
  rw [show resolventValue b 0 = 0 by simp [resolventValue]]
  by_cases h : 0 < x
  · rw [resolventValue,ite_eq_left h]
    have hx' : x < d⁻¹ := by simpa [Real.dist_eq,abs_of_pos h] using hx
    have hdlt : d < x⁻¹ := by
      have h' := (inv_lt_inv₀ (inv_pos.mpr hd) h).mpr hx'
      simpa using h'
    have hh : r ≤ x⁻¹-1 := by dsimp [d] at hdlt; linarith [le_max_left r (0:ℝ)]
    exact hr _ hh
  · simp [resolventValue,h,hε]

theorem resolventValue_range (b : HuangMultiplier) {x : ℝ} (hx : x ∈ Icc 0 1) :
    resolventValue b x ∈ Icc 0 b.endpoint := by
  by_cases h : 0 < x
  · rw [resolventValue,ite_eq_left h]
    have hh : 1 ≤ x⁻¹ := (one_le_inv₀ h).mpr hx.2
    exact (laplaceValue_range b _ (by linarith)).1
  · simp [resolventValue,h,(endpoint_gt_one b).le.trans' zero_le_one]

theorem resolventValue_one (b : HuangMultiplier) : resolventValue b 1 = b.endpoint := by
  rw [resolventValue,ite_eq_left zero_lt_one,inv_one,sub_self,laplaceValue_zero]

/-- Below the quarter threshold the positive imaginary branch determines
the multiplier on a neighborhood of any positive inverse-resolvent point. -/
theorem resolventValue_differentiableAt_below_quarter (b : HuangMultiplier)
    (x : ℝ) (hx : 0 < x) (hEnergy : x⁻¹-1 < 1/4) :
    DifferentiableAt ℝ (resolventValue b) x := by
  let t := fun y : ℝ => 1/4-(y⁻¹-1)
  have hT : DifferentiableAt ℝ t x := by
    dsimp only [t]
    fun_prop (disch := exact hx.ne')
  have hPos : 0 < t x := sub_pos.mpr hEnergy
  have hCoord : DifferentiableAt ℝ (coordinate b) (t x) :=
    (coordinate_hasDerivAt_pos b hPos).differentiableAt
  apply (hCoord.comp x hT).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx,
    hT.continuousAt.tendsto.eventually (Ioi_mem_nhds hPos)] with y hy ht
  rw [resolventValue,ite_eq_left (show 0<y from hy),laplaceValue]
  have hLess : y⁻¹-1 ≤ (1:ℝ)/4 := sub_nonneg.mp (show 0 ≤ t y from
    (show 0 < t y from ht).le)
  rw [laplaceParameter_of_le _ hLess,coordinate_fourier,Complex.ofReal_re]
  rfl

theorem resolventValue_differentiableAt_one (b : HuangMultiplier) :
    DifferentiableAt ℝ (resolventValue b) 1 :=
  resolventValue_differentiableAt_below_quarter b 1 (by norm_num) (by norm_num)

end WP.V5.Spectral.HuangContinuous
