import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPeriodRayFinitePart
import Papers.WP.Proof.Analysis.Painleve.CCH.NativePeriodWronskianValue
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The actual small period supplies the analytic factor and its true Laurent residual. -/
noncomputable section
namespace WP.Analysis.PainleveActualFrobenius
open Complex Set Filter Metric PainleveNativeSmallCircle PainleveNativePeriodBasis
open PainleveNativeLowerContour
open scoped Topology

def frobeniusScale : ℂ := (Real.pi : ℂ) * I

def actualSmallFactor (s : ℂ) : ℂ := dslope nativeSmallCirclePeriod 0 s / frobeniusScale

def actualInverseFactorSquare (s : ℂ) : ℂ := (actualSmallFactor s)⁻¹ ^ 2

def actualLaurentResidual : ℂ → ℂ := dslope (dslope actualInverseFactorSquare 0) 0

lemma frobeniusScale_ne_zero : frobeniusScale ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero

lemma actualSmallFactor_zero : actualSmallFactor 0 = 1 := by
  simp only [actualSmallFactor, dslope_same, nativeSmallCirclePeriod_zero_deriv]
  exact div_self frobeniusScale_ne_zero

lemma actualSmallFactor_analytic : AnalyticOnNhd ℂ actualSmallFactor smallCircleDomain := by
  have hd : DifferentiableOn ℂ (dslope nativeSmallCirclePeriod 0) smallCircleDomain :=
    (Complex.differentiableOn_dslope
      (smallCircleDomain_open.mem_nhds smallCircleDomain_zero)).mpr
        nativeSmallCirclePeriod_analytic.differentiableOn
  exact (hd.div_const frobeniusScale).analyticOnNhd smallCircleDomain_open

lemma actualSmallPeriod_factor (s : ℂ) :
    nativeSmallCirclePeriod s = frobeniusScale * s * actualSmallFactor s := by
  have hh := sub_smul_dslope nativeSmallCirclePeriod (0 : ℂ) s
  simp only [sub_zero, nativeSmallCirclePeriod_zero, smul_eq_mul] at hh
  unfold actualSmallFactor
  rw [← hh]
  field_simp [frobeniusScale_ne_zero]

lemma actualSmallPeriod_second_zero :
    deriv (deriv nativeSmallCirclePeriod) 0 = -5 * frobeniusScale / 48 := by
  have ha := nativeSmallCirclePeriod_analytic 0 smallCircleDomain_zero
  have hcont := ha.deriv.deriv.continuousAt.tendsto.comp nativeImaginaryEnergy_tendsto_zero
  have hk := (actualSmallFactor_analytic 0 smallCircleDomain_zero).continuousAt.tendsto.comp
    nativeImaginaryEnergy_tendsto_zero
  have hden : Tendsto (fun t : ℝ => 12 * (3 * ((t : ℂ) * I) + 4))
      (𝓝[>] (0 : ℝ)) (𝓝 (48 : ℂ)) := by
    have hh := ((nativeImaginaryEnergy_tendsto_zero.const_mul (3 : ℂ)).add_const 4).const_mul
      (12 : ℂ)
    convert hh using 1
    norm_num
  have hh := ((hk.const_mul frobeniusScale).const_mul (-5 : ℂ)).div hden (by norm_num)
  rw [actualSmallFactor_zero, mul_one] at hh
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), deriv (deriv nativeSmallCirclePeriod) ((t : ℂ) * I) =
      -5 * (frobeniusScale * actualSmallFactor ((t : ℂ) * I)) /
        (12 * (3 * ((t : ℂ) * I) + 4)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by norm_num)] with t ht
    have hs := nativeImaginaryEnergy_mem ht.1 ht.2
    have hp := nativeSmallCirclePeriod_picard_fuchs_explicit hs.2
      (lowerContour_bad_parameters hs).1
    rw [actualSmallPeriod_factor] at hp
    have hz := (lowerContour_bad_parameters hs).1
    have h3 := (lowerContour_bad_parameters hs).2
    have h34 : 3 * ((t : ℂ) * I) + 4 ≠ 0 := by
      intro he
      apply h3
      linear_combination he / 3
    field_simp [hz, h34, Complex.ofReal_ne_zero.mpr ht.1.ne'] at hp ⊢
    linear_combination hp
  exact tendsto_nhds_unique (by simpa only [Function.comp_def] using hcont)
    (hh.congr' (he.mono fun _ h => h.symm))

lemma actualSmallPeriod_first_factor {s : ℂ} (hs : s ∈ smallCircleDomain) :
    deriv nativeSmallCirclePeriod s = frobeniusScale * actualSmallFactor s +
      frobeniusScale * s * deriv actualSmallFactor s := by
  have hk := (actualSmallFactor_analytic s hs).differentiableAt.hasDerivAt
  have hh := (((hasDerivAt_id s).mul hk).const_mul frobeniusScale)
  simp only [Pi.mul_apply, id_eq, one_mul] at hh
  have hH : HasDerivAt nativeSmallCirclePeriod
      (frobeniusScale * (actualSmallFactor s + s * deriv actualSmallFactor s)) s := by
    convert hh using 1
    · funext z
      rw [actualSmallPeriod_factor]
      ring
  rw [hH.deriv]
  ring

lemma actualSmallPeriod_second_factor {s : ℂ} (hs : s ∈ smallCircleDomain) :
    deriv (deriv nativeSmallCirclePeriod) s =
      frobeniusScale * (2 * deriv actualSmallFactor s +
        s * deriv (deriv actualSmallFactor) s) := by
  have ha := actualSmallFactor_analytic s hs
  have hh := (ha.differentiableAt.hasDerivAt.const_mul frobeniusScale).add
    (((hasDerivAt_id s).mul ha.deriv.differentiableAt.hasDerivAt).const_mul frobeniusScale)
  simp only [Pi.mul_apply, id_eq, one_mul] at hh
  have he : (fun z => frobeniusScale * actualSmallFactor z +
      frobeniusScale * (z * deriv actualSmallFactor z)) =ᶠ[𝓝 s]
        deriv nativeSmallCirclePeriod := by
    filter_upwards [smallCircleDomain_open.mem_nhds hs] with z hz
    rw [actualSmallPeriod_first_factor hz]
    ring
  have hH := hh.congr_of_eventuallyEq he.symm
  rw [hH.deriv]
  ring

lemma actualSmallFactor_deriv_zero : deriv actualSmallFactor 0 = -5 / 96 := by
  have hh := actualSmallPeriod_second_factor smallCircleDomain_zero
  rw [actualSmallPeriod_second_zero] at hh
  field_simp at hh
  apply mul_left_cancel₀ frobeniusScale_ne_zero
  linear_combination -hh / 96

lemma actualFactor_exists_nonzero_radius :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 6 ∧ ∀ s : ℂ, ‖s‖ < r → actualSmallFactor s ≠ 0 := by
  have hn : actualSmallFactor 0 ≠ 0 := by rw [actualSmallFactor_zero]; norm_num
  have he := (actualSmallFactor_analytic 0 smallCircleDomain_zero).continuousAt.eventually_ne hn
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min r (1 / 6), lt_min hr (by norm_num), min_le_right _ _, ?_⟩
  intro s hs
  apply hR
  simpa only [dist_zero_right] using lt_of_lt_of_le hs (min_le_left _ _)

def actualFrobeniusRadius : ℝ := actualFactor_exists_nonzero_radius.choose

lemma actualFrobeniusRadius_pos : 0 < actualFrobeniusRadius :=
  actualFactor_exists_nonzero_radius.choose_spec.1
lemma actualFrobeniusRadius_le : actualFrobeniusRadius ≤ 1 / 6 :=
  actualFactor_exists_nonzero_radius.choose_spec.2.1
lemma actualSmallFactor_ne_zero {s : ℂ} (hs : ‖s‖ < actualFrobeniusRadius) :
    actualSmallFactor s ≠ 0 := actualFactor_exists_nonzero_radius.choose_spec.2.2 s hs

lemma actualFrobenius_mem {s : ℂ} (hs : s ∈ ball (0 : ℂ) actualFrobeniusRadius) :
    s ∈ smallCircleDomain :=
  lt_of_lt_of_le (by simpa only [mem_ball, dist_zero_right] using hs) actualFrobeniusRadius_le

lemma actualInverseFactorSquare_analytic :
    AnalyticOnNhd ℂ actualInverseFactorSquare (ball (0 : ℂ) actualFrobeniusRadius) := by
  intro s hs
  exact ((actualSmallFactor_analytic s (actualFrobenius_mem hs)).inv
    (actualSmallFactor_ne_zero (by simpa only [mem_ball, dist_zero_right] using hs))).pow 2

lemma actualInverseFactorSquare_zero : actualInverseFactorSquare 0 = 1 := by
  simp [actualInverseFactorSquare, actualSmallFactor_zero]

lemma actualInverseFactorSquare_deriv_zero : deriv actualInverseFactorSquare 0 = 5 / 48 := by
  have hk := (actualSmallFactor_analytic 0 smallCircleDomain_zero).differentiableAt.hasDerivAt
  have hi := (hk.inv (by rw [actualSmallFactor_zero]; norm_num)).pow 2
  have hh : HasDerivAt actualInverseFactorSquare (5 / 48) 0 := by
    convert hi using 1
    · rfl
    · simp only [Pi.inv_apply, actualSmallFactor_zero, actualSmallFactor_deriv_zero]
      norm_num
  exact hh.deriv

lemma actualLaurentResidual_analytic :
    AnalyticOnNhd ℂ actualLaurentResidual (ball (0 : ℂ) actualFrobeniusRadius) := by
  have hb : ball (0 : ℂ) actualFrobeniusRadius ∈ 𝓝 (0 : ℂ) :=
    ball_mem_nhds 0 actualFrobeniusRadius_pos
  have hd := (Complex.differentiableOn_dslope hb).mpr
    actualInverseFactorSquare_analytic.differentiableOn
  exact ((Complex.differentiableOn_dslope hb).mpr hd).analyticOnNhd isOpen_ball

/-- A genuine two-times removable remainder of the actual small-period factor. -/
lemma actualLaurentResidual_identity (s : ℂ) :
    s ^ 2 * actualLaurentResidual s = actualInverseFactorSquare s - 1 - (5 / 48) * s := by
  have h1 := sub_smul_dslope actualInverseFactorSquare (0 : ℂ) s
  have h2 := sub_smul_dslope (dslope actualInverseFactorSquare 0) (0 : ℂ) s
  simp only [sub_zero, smul_eq_mul, dslope_same, actualInverseFactorSquare_zero,
    actualInverseFactorSquare_deriv_zero] at h1 h2
  unfold actualLaurentResidual
  linear_combination s * h2 + h1

end WP.Analysis.PainleveActualFrobenius
