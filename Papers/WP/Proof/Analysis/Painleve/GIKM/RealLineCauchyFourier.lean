import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The ordinary Cauchy integral on a straight real contour as a Fourier
and Laplace integral, with the corresponding contractive spectral cut on L². -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology ENNReal SchwartzMap ContDiff

def cauchyFactor : ℂ := 2 * (Real.pi : ℂ) * I

private lemma cauchyFactor_mul_re (z : ℂ) : (cauchyFactor * z).re =
    -2 * Real.pi * z.im := by
  simp [cauchyFactor, Complex.mul_re, Complex.mul_im]

private lemma cauchyPositiveExponent_neg {z : ℂ} (hz : 0 < z.im) :
    (cauchyFactor * z).re < 0 := by
  rw [cauchyFactor_mul_re]
  nlinarith [mul_pos Real.pi_pos hz]

/-- The complex spectral factor equals the original upper-half-plane
Cauchy kernel on the literal positive frequency half-line. -/
theorem upper_cauchy_kernel_eq_frequency_integral {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    (∫ ξ : ℝ in Ioi 0, exp (cauchyFactor * (z - (x : ℂ)) * (ξ : ℂ))) =
      (cauchyFactor * ((x : ℂ) - z))⁻¹ := by
  have hneg := cauchyPositiveExponent_neg (z := z - (x : ℂ)) (by simpa using hz)
  rw [integral_exp_mul_complex_Ioi hneg]
  simp only [ofReal_zero, mul_zero, exp_zero, neg_div, one_div]
  rw [← inv_neg, ← mul_neg, neg_sub]

/-- Fourier and Laplace representation of the actual real-contour
Cauchy integral at points strictly above the contour. -/
theorem upper_cauchy_integral_eq_fourier (f : ℝ → ℂ) (hf : Integrable f)
    {z : ℂ} (hz : 0 < z.im) :
    (∫ x : ℝ, f x * (cauchyFactor * ((x : ℂ) - z))⁻¹) =
        ∫ ξ : ℝ in Ioi 0, exp (cauchyFactor * z * (ξ : ℂ)) * 𝓕 f ξ := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let K (x ξ : ℝ) := exp (cauchyFactor * (z - (x : ℂ)) * (ξ : ℂ))
  have hE : Integrable (fun ξ : ℝ => exp (cauchyFactor * z * (ξ : ℂ))) ν :=
    integrableOn_exp_mul_complex_Ioi (cauchyPositiveExponent_neg hz) 0
  have hnorm (x ξ : ℝ) : ‖K x ξ‖ = ‖exp (cauchyFactor * z * (ξ : ℂ))‖ := by
    have he : cauchyFactor.re = 0 := by simp [cauchyFactor, Complex.mul_re]
    simp [K, norm_exp, Complex.mul_re, he]
  have hK : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
    dsimp [K]
    fun_prop
  have hProd : Integrable (fun p : ℝ × ℝ => f p.1 * K p.1 p.2) (volume.prod ν) := by
    apply (hf.norm.mul_prod hE.norm).mono'
      (hf.aestronglyMeasurable.comp_fst.mul hK.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun p => by
      change ‖f p.1 * K p.1 p.2‖ ≤ _
      rw [norm_mul, hnorm]
  have hLeft (x : ℝ) :
      (∫ ξ : ℝ, f x * K x ξ ∂ν) = f x * (cauchyFactor * ((x : ℂ) - z))⁻¹ := by
    rw [integral_const_mul]
    exact congrArg (fun c : ℂ => f x * c) (upper_cauchy_kernel_eq_frequency_integral hz x)
  have hRight (ξ : ℝ) :
      (∫ x : ℝ, f x * K x ξ) = exp (cauchyFactor * z * (ξ : ℂ)) * 𝓕 f ξ := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [smul_eq_mul, ← mul_assoc, ← exp_add]
      unfold K
      rw [show cauchyFactor * (z - (x : ℂ)) * (ξ : ℂ) =
          cauchyFactor * z * (ξ : ℂ) + ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I by
        unfold cauchyFactor
        push_cast
        ring]
      ring
  change _ = ∫ ξ : ℝ, exp (cauchyFactor * z * (ξ : ℂ)) * 𝓕 f ξ ∂ν
  simp_rw [← hLeft, ← hRight]
  exact integral_integral_swap hProd

private abbrev RealLineL2 := Lp ℂ 2 (volume : Measure ℝ)

private def restrictFrequency (s : Set ℝ) (hs : MeasurableSet s)
    (f : RealLineL2) : RealLineL2 :=
  ((Lp.memLp f).indicator hs).toLp (s.indicator f)

private theorem norm_restrictFrequency_le (s : Set ℝ) (hs : MeasurableSet s)
    (f : RealLineL2) : ‖restrictFrequency s hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [((Lp.memLp f).indicator hs).coeFn_toLp] with x hx
  rw [show restrictFrequency s hs f x = s.indicator f x from hx]
  by_cases h : x ∈ s
  · simp [h]
  · simp [h]

/-- The positive-frequency L² operator for the upper straight contour. -/
def upperCauchyProjection (f : RealLineL2) : RealLineL2 :=
  𝓕⁻ (restrictFrequency (Ioi 0) measurableSet_Ioi (𝓕 f))

/-- Plancherel gives the exact unit upper bound for the Fourier half-line cut. -/
theorem norm_upperCauchyProjection_le (f : RealLineL2) :
    ‖upperCauchyProjection f‖ ≤ ‖f‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (restrictFrequency (Ioi 0) measurableSet_Ioi (𝓕 f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, ← Lp.norm_fourier_eq f]
  exact norm_restrictFrequency_le _ _ _

private def dampPositiveFrequency (y : ℝ) (g : RealLineL2) (ξ : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun ξ => (Real.exp (-2 * Real.pi * |y| * ξ) : ℂ) * g ξ) ξ

private lemma damping_nonpos (y : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    -2 * Real.pi * |y| * ξ ≤ 0 := by
  have hp : 0 ≤ 2 * Real.pi * |y| * ξ := by positivity
  linarith

private lemma dampPositiveFrequency_memLp (y : ℝ) (g : RealLineL2) :
    MemLp (dampPositiveFrequency y g) 2 volume := by
  apply (Lp.memLp g).of_le
  · apply AEStronglyMeasurable.indicator _ measurableSet_Ioi
    have h : Continuous fun ξ : ℝ => (Real.exp (-2 * Real.pi * |y| * ξ) : ℂ) := by fun_prop
    exact h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  · exact ae_of_all _ fun ξ => by
      by_cases hξ : ξ ∈ Ioi (0 : ℝ)
      · simp only [dampPositiveFrequency, indicator_of_mem hξ, norm_mul, norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
          (damping_nonpos y (mem_Ioi.mp hξ)))
      · simp [dampPositiveFrequency, indicator_of_notMem hξ]

private lemma dampPositiveFrequency_zero (g : RealLineL2) :
    dampPositiveFrequency 0 g = (Ioi (0 : ℝ)).indicator g := by
  funext ξ
  by_cases hξ : ξ ∈ Ioi (0 : ℝ) <;> simp [dampPositiveFrequency, hξ]

private lemma dampPositiveFrequency_sub_bound (y : ℝ) (g : RealLineL2) (ξ : ℝ) :
    ‖dampPositiveFrequency y g ξ - dampPositiveFrequency 0 g ξ‖ ≤ ‖g ξ‖ := by
  by_cases hξ : ξ ∈ Ioi (0 : ℝ)
  · simp only [dampPositiveFrequency, indicator_of_mem hξ, abs_zero, mul_zero, zero_mul,
      Real.exp_zero, ofReal_one, one_mul, ← sub_one_mul, norm_mul]
    have h := Real.exp_le_one_iff.mpr (damping_nonpos y (mem_Ioi.mp hξ))
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [Real.exp_pos (-2 * Real.pi * |y| * ξ)])
  · simp [dampPositiveFrequency, indicator_of_notMem hξ]

/-- The Fourier representation at height y uses the actual exponential
damping of the positive frequencies. -/
def upperCauchyAtHeight (y : ℝ) (f : RealLineL2) : RealLineL2 :=
  let g := 𝓕 f
  𝓕⁻ ((dampPositiveFrequency_memLp y g).toLp (dampPositiveFrequency y g))

/-- The positive-frequency upper boundary value is the strong L² limit
of the Fourier-Laplace family as the height decreases to zero. -/
theorem upperCauchyAtHeight_tendsto (f : RealLineL2) :
    Tendsto (fun y : ℝ => upperCauchyAtHeight y f) (𝓝 0) (𝓝 (upperCauchyProjection f)) := by
  let g := 𝓕 f
  let D (y : ℝ) := dampPositiveFrequency y g
  have hD (y : ℝ) : MemLp (D y) 2 volume := dampPositiveFrequency_memLp y g
  have hLim : Tendsto (fun y : ℝ => (hD y).toLp (D y)) (𝓝 0) (𝓝 ((hD 0).toLp (D 0))) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D hD (D 0) (hD 0)).mpr
    have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hpT : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by norm_num
    have hInt : Tendsto (fun y : ℝ => ∫⁻ ξ : ℝ, ‖D y ξ - D 0 ξ‖ₑ ^ (2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have hFin := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hpT
        (Lp.aestronglyMeasurable g)).mp (Lp.eLpNorm_lt_top g)
      have h := tendsto_lintegral_filter_of_dominated_convergence'
        (μ := volume) (f := fun _ : ℝ => 0)
        (fun ξ : ℝ => ‖g ξ‖ₑ ^ (2 : ℝ))
        (Eventually.of_forall fun y =>
          ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
            ((hD y).sub (hD 0)).aestronglyMeasurable.enorm)
        (Eventually.of_forall fun y => ae_of_all _ fun ξ => ENNReal.rpow_le_rpow
          (enorm_le_iff_norm_le.mpr (dampPositiveFrequency_sub_bound y g ξ)) (by norm_num))
        (by simpa using hFin.ne)
        (ae_of_all _ fun ξ => by
          have hContinuous : Continuous (fun y : ℝ => D y ξ) := by
            by_cases hξ : ξ ∈ Ioi (0 : ℝ)
            · simp only [D, dampPositiveFrequency, indicator_of_mem hξ]
              fun_prop
            · simp only [D, dampPositiveFrequency, indicator_of_notMem hξ]
              exact continuous_const
          have hd := (hContinuous.continuousAt.tendsto (x := 0)).sub_const (D 0 ξ)
          have he := continuous_enorm.continuousAt.tendsto.comp hd
          simpa [Function.comp_def] using he.ennrpow_const (2 : ℝ))
      simpa only [lintegral_zero, Function.comp_def, Pi.sub_apply] using h
    have hPowered := hInt.ennrpow_const (1 / 2 : ℝ)
    have hnorm (y : ℝ) : eLpNorm (D y - D 0) 2 volume =
        (∫⁻ ξ : ℝ, ‖D y ξ - D 0 ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT
        ((hD y).sub (hD 0)).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
    simp_rw [hnorm]
    simpa using hPowered
  have he : (hD 0).toLp (D 0) = restrictFrequency (Ioi 0) measurableSet_Ioi g := by
    apply Lp.ext
    filter_upwards [(hD 0).coeFn_toLp, ((Lp.memLp g).indicator measurableSet_Ioi).coeFn_toLp]
      with ξ hξ hξ'
    exact hξ.trans ((congrFun (dampPositiveFrequency_zero g) ξ).trans hξ'.symm)
  rw [he] at hLim
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.continuousAt.tendsto.comp hLim

private lemma fourierInv_real_integrand (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, exp (cauchyFactor * (x : ℂ) * (ξ : ℂ)) * g ξ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only
    rw [smul_eq_mul]
    congr 2
    unfold cauchyFactor
    push_cast
    ring

private lemma integral_mul_fourierInv_swap (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, f x * 𝓕⁻ g x) = ∫ ξ, 𝓕⁻ f ξ * g ξ := by
  let K (x ξ : ℝ) := exp (cauchyFactor * (x : ℂ) * (ξ : ℂ))
  have hK (x ξ : ℝ) : ‖K x ξ‖ = 1 := by
    simp [K, norm_exp, cauchyFactor, Complex.mul_re, Complex.mul_im]
  have hKc : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
    dsimp [K]
    fun_prop
  have hProd : Integrable (fun p : ℝ × ℝ => f p.1 * (K p.1 p.2 * g p.2)) (volume.prod volume) := by
    refine (hf.norm.mul_prod hg.norm).mono'
      (hf.aestronglyMeasurable.comp_fst.mul (hKc.aestronglyMeasurable.mul
        hg.aestronglyMeasurable.comp_snd)) ?_
    exact ae_of_all _ fun p => by
      change ‖f p.1 * (K p.1 p.2 * g p.2)‖ ≤ _
      rw [norm_mul, norm_mul, hK, one_mul]
  have hKsymm (x ξ : ℝ) : K x ξ = K ξ x := by
    unfold K
    congr 1
    ring
  calc
    _ = ∫ x : ℝ, ∫ ξ : ℝ, f x * (K x ξ * g ξ) := by
      simp_rw [fourierInv_real_integrand, integral_const_mul, K]
    _ = ∫ ξ : ℝ, ∫ x : ℝ, f x * (K x ξ * g ξ) := integral_integral_swap hProd
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        dsimp only
        rw [fourierInv_real_integrand, ← integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change f x * (K x ξ * g ξ) = (K ξ x * f x) * g ξ
          rw [hKsymm x ξ]
          ring

private lemma lp_fourierInv_ae_eq_integral (g : RealLineL2) (hg : Integrable (g : ℝ → ℂ)) :
    ((𝓕⁻ g : RealLineL2) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (g : ℝ → ℂ) := by
  have hCont : Continuous (𝓕⁻ (g : ℝ → ℂ)) := by
    have hCont' : Continuous (𝓕 (g : ℝ → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg
    change Continuous (fun x : ℝ => 𝓕⁻ (g : ℝ → ℂ) x)
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact hCont'.comp continuous_neg
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hCont.locallyIntegrable ?_
  intro φ hφ hSupp
  have hComp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hSupp.comp_left rfl
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ : 𝓢(ℝ, ℂ) := hComp.toSchwartzMap hSmooth
  have hDistribution := congrArg (fun D : 𝓢'(ℝ, ℂ) => D ψ)
    (Lp.fourierInv_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.fourierInv_coe, smul_eq_mul] at hDistribution
  have hSwap := integral_mul_fourierInv_swap ψ g ψ.integrable hg
  simp_rw [← Complex.coe_smul]
  exact hDistribution.symm.trans hSwap.symm

set_option maxHeartbeats 900000 in
-- The Schwartz-to-L² comparison elaborates both Fourier instances on the same space.
/-- At a positive height, the L² Fourier-Laplace family on Schwartz input
is represented almost everywhere by the literal straight-contour integral. -/
theorem upperCauchyAtHeight_ae_eq_integral (f : 𝓢(ℝ, ℂ)) {y : ℝ} (hy : 0 < y) :
    (upperCauchyAtHeight y (f.toLp 2) : ℝ → ℂ) =ᵐ[volume]
      (fun x : ℝ => ∫ v : ℝ,
        f v * (cauchyFactor * ((v : ℂ) - ((x : ℂ) + (y : ℂ) * I)))⁻¹) := by
  let g : RealLineL2 := 𝓕 (f.toLp 2)
  let G : RealLineL2 := (dampPositiveFrequency_memLp y g).toLp (dampPositiveFrequency y g)
  have hFreq : (G : ℝ → ℂ) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator
        (fun ξ => (Real.exp (-2 * Real.pi * y * ξ) : ℂ) * (𝓕 f : 𝓢(ℝ, ℂ)) ξ) := by
    have he : (g : ℝ → ℂ) =ᵐ[volume] (𝓕 f : 𝓢(ℝ, ℂ)) := by
      dsimp only [g]
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 f : 𝓢(ℝ, ℂ)).coeFn_toLp 2 volume
    filter_upwards [(dampPositiveFrequency_memLp y g).coeFn_toLp, he] with ξ hξ hh
    dsimp only [G]
    rw [hξ]
    by_cases hPos : ξ ∈ Ioi (0 : ℝ)
    · simp [dampPositiveFrequency, hPos, abs_of_pos hy, hh]
    · simp [dampPositiveFrequency, hPos]
  have hG : Integrable (G : ℝ → ℂ) := by
    apply Integrable.congr _ hFreq.symm
    apply ((𝓕 f : 𝓢(ℝ, ℂ)).integrable (μ := volume)).norm.mono'
    · exact ((continuous_ofReal.comp (by fun_prop : Continuous (fun ξ : ℝ =>
        Real.exp (-2 * Real.pi * y * ξ)))).aestronglyMeasurable.mul
          (𝓕 f : 𝓢(ℝ, ℂ)).continuous.aestronglyMeasurable).indicator measurableSet_Ioi
    · exact ae_of_all _ fun ξ => by
        by_cases hξ : ξ ∈ Ioi (0 : ℝ)
        · simp only [indicator_of_mem hξ, norm_mul, norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
            simpa only [abs_of_pos hy] using damping_nonpos y (mem_Ioi.mp hξ)))
        · simp [indicator_of_notMem hξ]
  filter_upwards [lp_fourierInv_ae_eq_integral G hG] with x hx
  change (𝓕⁻ G : RealLineL2) x = _
  rw [hx, fourierInv_real_integrand, upper_cauchy_integral_eq_fourier f f.integrable
      (by simpa using hy)]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hFreq] with ξ hξ
  rw [hξ]
  by_cases hPos : ξ ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hPos, ← SchwartzMap.fourier_coe]
    rw [ofReal_exp, ← mul_assoc, ← exp_add]
    congr 2
    unfold cauchyFactor
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [indicator_of_notMem hPos]

/-- The lower straight-contour boundary operator uses the complementary
frequencies with the sign of the Cauchy kernel below the contour. -/
def lowerCauchyProjection (f : RealLineL2) : RealLineL2 :=
  -𝓕⁻ (restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl (𝓕 f))

theorem norm_lowerCauchyProjection_le (f : RealLineL2) :
    ‖lowerCauchyProjection f‖ ≤ ‖f‖ := by
  change ‖-(Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl (𝓕 f))‖ ≤ _
  rw [norm_neg, LinearIsometryEquiv.norm_map, ← Lp.norm_fourier_eq f]
  exact norm_restrictFrequency_le _ _ _

/-- The two straight-line spectral boundary operators have the exact L²
Plemelj difference, with the original orientation on the real line. -/
theorem upper_sub_lowerCauchyProjection (f : RealLineL2) :
    upperCauchyProjection f - lowerCauchyProjection f = f := by
  let g : RealLineL2 := 𝓕 f
  let p := restrictFrequency (Ioi 0) measurableSet_Ioi g
  let q := restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl g
  have he : p + q = g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add p q, ((Lp.memLp g).indicator measurableSet_Ioi).coeFn_toLp,
      ((Lp.memLp g).indicator measurableSet_Ioi.compl).coeFn_toLp] with ξ h hP hQ
    rw [h, Pi.add_apply, show p ξ = (Ioi (0 : ℝ)).indicator g ξ from hP,
      show q ξ = (Ioi (0 : ℝ))ᶜ.indicator g ξ from hQ]
    by_cases hξ : ξ ∈ Ioi (0 : ℝ)
    · have hn : ξ ∉ (Ioi (0 : ℝ))ᶜ := fun h => h hξ
      rw [indicator_of_mem hξ, indicator_of_notMem hn, add_zero]
    · have hc : ξ ∈ (Ioi (0 : ℝ))ᶜ := hξ
      rw [indicator_of_notMem hξ, indicator_of_mem hc, zero_add]
  change 𝓕⁻ p - (-𝓕⁻ q) = f
  rw [sub_neg_eq_add]
  calc
    _ = 𝓕⁻ (p + q) := ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.map_add p q).symm
    _ = f := by rw [he]; exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply f

private lemma restrictFrequency_sub (s : Set ℝ) (hs : MeasurableSet s) (u v : RealLineL2) :
    restrictFrequency s hs (u - v) = restrictFrequency s hs u - restrictFrequency s hs v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_sub (restrictFrequency s hs u)
      (restrictFrequency s hs v), ((Lp.memLp (u - v)).indicator hs).coeFn_toLp,
    ((Lp.memLp u).indicator hs).coeFn_toLp, ((Lp.memLp v).indicator hs).coeFn_toLp]
      with ξ huv hsub hw hu hv
  rw [hsub, Pi.sub_apply, show restrictFrequency s hs (u - v) ξ =
      s.indicator (u - v) ξ from hw, show restrictFrequency s hs u ξ = s.indicator u ξ from hu,
    show restrictFrequency s hs v ξ = s.indicator v ξ from hv]
  by_cases hξ : ξ ∈ s
  · rw [indicator_of_mem hξ, indicator_of_mem hξ, indicator_of_mem hξ, huv, Pi.sub_apply]
  · simp only [indicator_of_notMem hξ, sub_self]

theorem lowerCauchyProjection_sub (u v : RealLineL2) :
    lowerCauchyProjection (u - v) = lowerCauchyProjection u - lowerCauchyProjection v := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  change -F.symm (restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl (F (u - v))) =
    -F.symm (restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl (F u)) -
      -F.symm (restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl (F v))
  rw [F.map_sub, restrictFrequency_sub, F.symm.map_sub]
  abel

private def reflectRealLineL2 : RealLineL2 →ₗᵢ[ℂ] RealLineL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => -x) (Measure.measurePreserving_neg volume)

private lemma reflectRealLineL2_ae (f : RealLineL2) :
    (reflectRealLineL2 f : ℝ → ℂ) =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

private lemma reflectRealLineL2_eq_fourier_square (f : RealLineL2) :
    reflectRealLineL2 f = 𝓕 (𝓕 f) := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  apply DenseRange.induction_on (p := fun f : RealLineL2 => reflectRealLineL2 f = 𝓕 (𝓕 f))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) f
  · exact isClosed_eq reflectRealLineL2.continuous (F.continuous.comp F.continuous)
  intro g
  change reflectRealLineL2 (g.toLp 2) = 𝓕 (𝓕 (g.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (g.coeFn_toLp 2 : (g.toLp 2 : ℝ → ℂ) =ᵐ[volume] g)
  filter_upwards [reflectRealLineL2_ae (g.toLp 2),
    (𝓕 (𝓕 g) : 𝓢(ℝ, ℂ)).coeFn_toLp 2, h] with x h₁ h₂ h₃
  rw [h₁, h₂]
  change (g.toLp 2) (-x) = (𝓕 (𝓕 g) : 𝓢(ℝ, ℂ)) x
  rw [show (g.toLp 2 volume) (-x) = g (-x) from by
    simpa only [Function.comp_apply] using h₃]
  have hPair : 𝓕⁻ (𝓕 g : 𝓢(ℝ, ℂ)) = g := FourierPair.fourierInv_fourier_eq g
  calc
    _ = (𝓕⁻ (𝓕 g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) (-x) :=
      congrArg (fun u : 𝓢(ℝ, ℂ) => u (-x)) hPair.symm
    _ = _ := by rw [SchwartzMap.fourierInv_apply_eq]; simp

private lemma reflectRealLineL2_fourier (f : RealLineL2) :
    reflectRealLineL2 (𝓕 f) = 𝓕 (reflectRealLineL2 f) := by
  rw [reflectRealLineL2_eq_fourier_square, reflectRealLineL2_eq_fourier_square]

private lemma reflectRealLineL2_fourierInv (f : RealLineL2) :
    reflectRealLineL2 (𝓕⁻ f) = 𝓕⁻ (reflectRealLineL2 f) := by
  rw [reflectRealLineL2_eq_fourier_square, reflectRealLineL2_eq_fourier_square]
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  change F (F (F.symm f)) = F.symm (F (F f))
  rw [F.apply_symm_apply, F.symm_apply_apply]

private lemma reflectPositiveFrequency (f : RealLineL2) :
    reflectRealLineL2 (restrictFrequency (Ioi 0) measurableSet_Ioi (reflectRealLineL2 f)) =
      restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl f := by
  let g := restrictFrequency (Ioi 0) measurableSet_Ioi (reflectRealLineL2 f)
  have hPos : (g : ℝ → ℂ) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (reflectRealLineL2 f) :=
    ((Lp.memLp (reflectRealLineL2 f)).indicator measurableSet_Ioi).coeFn_toLp
  have hComp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    |>.ae_eq_comp hPos
  have hF := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (reflectRealLineL2_ae f)
  apply Lp.ext
  filter_upwards [reflectRealLineL2_ae g, hComp, hF,
    ((Lp.memLp f).indicator (s := (Ioi 0)ᶜ) measurableSet_Ioi.compl).coeFn_toLp,
    (volume : Measure ℝ).ae_ne 0] with x h₁ h₂ h₃ h₄ hx
  change reflectRealLineL2 g x = restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl f x
  rw [h₁, show g (-x) = (Ioi (0 : ℝ)).indicator (reflectRealLineL2 f) (-x) from h₂,
    show restrictFrequency (Ioi 0)ᶜ measurableSet_Ioi.compl f x =
      (Ioi (0 : ℝ))ᶜ.indicator f x from h₄]
  have he : reflectRealLineL2 f (-x) = f x := by simpa only [Function.comp_apply, neg_neg] using h₃
  have hi : (-x : ℝ) ∈ Ioi 0 ↔ x ∈ (Ioi (0 : ℝ))ᶜ := by
    simp only [mem_Ioi, mem_compl_iff, not_lt, Right.neg_pos_iff]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩
  by_cases hb : (-x : ℝ) ∈ Ioi 0
  · rw [indicator_of_mem hb, indicator_of_mem (hi.mp hb), he]
  · rw [indicator_of_notMem hb, indicator_of_notMem (fun e => hb (hi.mpr e))]

private lemma lowerCauchyProjection_eq_reflected (f : RealLineL2) :
    lowerCauchyProjection f = -reflectRealLineL2 (upperCauchyProjection (reflectRealLineL2 f)) := by
  rw [upperCauchyProjection, reflectRealLineL2_fourierInv, ← reflectRealLineL2_fourier,
    reflectPositiveFrequency]
  rfl

/-- The lower Fourier–Laplace family at a depth y uses the same literal
Cauchy contour, with the sign corresponding to a point below it. -/
def lowerCauchyAtDepth (y : ℝ) (f : RealLineL2) : RealLineL2 :=
  -reflectRealLineL2 (upperCauchyAtHeight y (reflectRealLineL2 f))

theorem lowerCauchyAtDepth_tendsto (f : RealLineL2) :
    Tendsto (fun y : ℝ => lowerCauchyAtDepth y f) (𝓝 0) (𝓝 (lowerCauchyProjection f)) := by
  rw [lowerCauchyProjection_eq_reflected]
  exact (reflectRealLineL2.continuous.continuousAt.tendsto.comp
    (upperCauchyAtHeight_tendsto (reflectRealLineL2 f))).neg

private def reflectSchwartz (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) f

private lemma reflectSchwartz_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : reflectSchwartz f x = f (-x) := by
  simp [reflectSchwartz]

private lemma reflectRealLineL2_toLp (f : 𝓢(ℝ, ℂ)) :
    reflectRealLineL2 (f.toLp 2) = (reflectSchwartz f).toLp 2 := by
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (f.coeFn_toLp 2 : (f.toLp 2 : ℝ → ℂ) =ᵐ[volume] f)
  filter_upwards [reflectRealLineL2_ae (f.toLp 2), (reflectSchwartz f).coeFn_toLp 2,
    h] with x h₁ h₂ h₃
  rw [h₁, h₂, reflectSchwartz_apply]
  exact h₃

/-- Below the original real contour, the Fourier–Laplace family
has the literal Cauchy integral as its almost-everywhere representative. -/
theorem lowerCauchyAtDepth_ae_eq_integral (f : 𝓢(ℝ, ℂ)) {y : ℝ} (hy : 0 < y) :
    (lowerCauchyAtDepth y (f.toLp 2) : ℝ → ℂ) =ᵐ[volume]
      (fun x : ℝ => ∫ v : ℝ,
        f v * (cauchyFactor * ((v : ℂ) - ((x : ℂ) - (y : ℂ) * I)))⁻¹) := by
  rw [lowerCauchyAtDepth, reflectRealLineL2_toLp]
  let u := upperCauchyAtHeight y (reflectSchwartz f |>.toLp 2)
  have hUpper := upperCauchyAtHeight_ae_eq_integral (reflectSchwartz f) hy
  have hComp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    |>.ae_eq_comp hUpper
  filter_upwards [Lp.coeFn_neg (reflectRealLineL2 u), reflectRealLineL2_ae u, hComp] with x h₁ h₂ h₃
  rw [h₁, Pi.neg_apply, h₂]
  change -u (-x) = _
  rw [show u (-x) = ∫ v : ℝ, reflectSchwartz f v *
    (cauchyFactor * ((v : ℂ) - (((-x : ℝ) : ℂ) + (y : ℂ) * I)))⁻¹ from h₃]
  let G := fun v : ℝ => f v * (cauchyFactor * ((v : ℂ) - ((x : ℂ) - (y : ℂ) * I)))⁻¹
  rw [show (∫ v : ℝ, G v) = ∫ v : ℝ, G (-v) from
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding G).symm, ← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  simp only [reflectSchwartz_apply, G, ofReal_neg]
  have he : cauchyFactor * ((v : ℂ) - (-(x : ℂ) + (y : ℂ) * I)) =
      -(cauchyFactor * (-(v : ℂ) - ((x : ℂ) - (y : ℂ) * I))) := by ring
  rw [he, inv_neg, mul_neg, neg_neg]

private lemma lp_fourier_ae_eq_integral (f : RealLineL2) (hf : Integrable (f : ℝ → ℂ)) :
    ((𝓕 f : RealLineL2) : ℝ → ℂ) =ᵐ[volume] 𝓕 (f : ℝ → ℂ) := by
  have hReflect : reflectRealLineL2 (𝓕⁻ f) = 𝓕 f := by
    rw [reflectRealLineL2_eq_fourier_square]
    let F := Lp.fourierTransformₗᵢ ℝ ℂ
    change F (F (F.symm f)) = F f
    rw [F.apply_symm_apply]
  rw [← hReflect]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (lp_fourierInv_ae_eq_integral f hf)
  filter_upwards [reflectRealLineL2_ae (𝓕⁻ f), h] with x hx hInv
  have hInv' : (𝓕⁻ f : RealLineL2) (-x) = (𝓕⁻ (f : ℝ → ℂ)) (-x) := by
    simpa only [Function.comp_apply] using hInv
  rw [hx, hInv', Real.fourierInv_eq_fourier_neg, neg_neg]

private lemma norm_real_fourier_le (f : ℝ → ℂ) (hf : Integrable f) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ ∫ v : ℝ, ‖f v‖ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply norm_integral_le_of_norm_le hf.norm
  exact .of_forall fun v => by
    rw [norm_smul, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]

/-- For any integrable L² density, the positive-height Fourier operator
has the literal ordinary Cauchy integral as its almost-everywhere representative. -/
theorem upperCauchyAtHeight_ae_eq_integral_of_integrable
    (f : RealLineL2) (hf : Integrable (f : ℝ → ℂ)) {y : ℝ} (hy : 0 < y) :
    (upperCauchyAtHeight y f : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => ∫ v : ℝ, f v * (cauchyFactor * ((v : ℂ) - ((x : ℂ) + (y : ℂ) * I)))⁻¹ := by
  let g : RealLineL2 := 𝓕 f
  let G : RealLineL2 := (dampPositiveFrequency_memLp y g).toLp (dampPositiveFrequency y g)
  let D := fun ξ : ℝ => (Real.exp (-2 * Real.pi * y * ξ) : ℂ) * 𝓕 (f : ℝ → ℂ) ξ
  have hFreq : (G : ℝ → ℂ) =ᵐ[volume] (Ioi (0 : ℝ)).indicator D := by
    filter_upwards [(dampPositiveFrequency_memLp y g).coeFn_toLp,
      lp_fourier_ae_eq_integral f hf] with ξ hξ hh
    dsimp only [G]
    rw [hξ]
    by_cases hPos : ξ ∈ Ioi (0 : ℝ)
    · simp [D, dampPositiveFrequency, hPos, abs_of_pos hy, show g ξ = 𝓕 (f : ℝ → ℂ) ξ from hh]
    · simp [dampPositiveFrequency, hPos]
  have hG : Integrable (G : ℝ → ℂ) := by
    apply Integrable.congr _ hFreq.symm
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hD : Continuous D := (continuous_ofReal.comp (by fun_prop)).mul
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hf)
    let B := ∫ v : ℝ, ‖f v‖
    have hExp := (integrableOn_exp_mul_Ioi (a := -2 * Real.pi * y)
      (by nlinarith only [mul_pos Real.pi_pos hy]) 0).mul_const B
    apply hExp.mono' hD.aestronglyMeasurable
    exact .of_forall fun ξ => by
      dsimp [D, B]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (norm_real_fourier_le f hf ξ) (Real.exp_pos _).le
  filter_upwards [lp_fourierInv_ae_eq_integral G hG] with x hx
  change (𝓕⁻ G : RealLineL2) x = _
  rw [hx, fourierInv_real_integrand, upper_cauchy_integral_eq_fourier f hf (by simpa using hy)]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hFreq] with ξ hξ
  rw [hξ]
  by_cases hPos : ξ ∈ Ioi (0 : ℝ)
  · simp only [D, indicator_of_mem hPos]
    rw [ofReal_exp, ← mul_assoc, ← exp_add]
    congr 2
    unfold cauchyFactor
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [hPos]

/-- The literal negative-height representative for every integrable L² density. -/
theorem lowerCauchyAtDepth_ae_eq_integral_of_integrable
    (f : RealLineL2) (hf : Integrable (f : ℝ → ℂ)) {y : ℝ} (hy : 0 < y) :
    (lowerCauchyAtDepth y f : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => ∫ v : ℝ, f v * (cauchyFactor * ((v : ℂ) - ((x : ℂ) - (y : ℂ) * I)))⁻¹ := by
  rw [lowerCauchyAtDepth]
  let g := reflectRealLineL2 f
  let u := upperCauchyAtHeight y g
  have hG : Integrable (g : ℝ → ℂ) := hf.comp_neg.congr (reflectRealLineL2_ae f).symm
  have hUpper := upperCauchyAtHeight_ae_eq_integral_of_integrable g hG hy
  have hComp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    |>.ae_eq_comp hUpper
  filter_upwards [Lp.coeFn_neg (reflectRealLineL2 u), reflectRealLineL2_ae u, hComp] with x h₁ h₂ h₃
  rw [h₁, Pi.neg_apply, h₂]
  change -u (-x) = _
  rw [show u (-x) = ∫ v : ℝ, g v *
    (cauchyFactor * ((v : ℂ) - (((-x : ℝ) : ℂ) + (y : ℂ) * I)))⁻¹ from h₃]
  let K := fun v : ℝ => f v * (cauchyFactor * ((v : ℂ) - ((x : ℂ) - (y : ℂ) * I)))⁻¹
  rw [show (∫ v : ℝ, K v) = ∫ v : ℝ, K (-v) from
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding K).symm, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [reflectRealLineL2_ae f] with v hv
  rw [show g v = f (-v) from hv]
  simp only [K, ofReal_neg]
  have he : cauchyFactor * ((v : ℂ) - (-(x : ℂ) + (y : ℂ) * I)) =
      -(cauchyFactor * (-(v : ℂ) - ((x : ℂ) - (y : ℂ) * I))) := by ring
  rw [he, inv_neg, mul_neg, neg_neg]

end WP.Analysis.PainleveCauchyActual
