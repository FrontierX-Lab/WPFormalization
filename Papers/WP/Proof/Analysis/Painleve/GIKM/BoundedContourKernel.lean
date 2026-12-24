import Papers.WP.Proof.Analysis.Painleve.GIKM.WeightedCauchySchur
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Bounded operators represented by the literal contour integrals. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open MeasureTheory Filter
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

/-- The section of a measurable Cauchy kernel at a fixed receiving point is measurable. -/
theorem measurable_contourKernel_row {K : X × Y → ℂ} (hK : Measurable K) (x : X) :
    Measurable (fun y => K (x, y)) :=
  hK.comp (show Measurable (fun y : Y => (x, y)) from measurable_const.prodMk measurable_id)

/-- The integral function associated to one source and one receiving contour component. -/
def contourKernelIntegral (ν : Measure Y) (K : X × Y → ℂ) (f : Y → ℂ) (x : X) : ℂ :=
  ∫ y, K (x, y) * f y ∂ν

private lemma eLpNorm_two_contour {Z : Type*} [MeasurableSpace Z] {ω : Measure Z} {b : Z → ℂ}
    (hm : AEStronglyMeasurable b ω) :
    eLpNorm b 2 ω = (∫⁻ z, ‖b z‖ₑ ^ (2 : ℕ) ∂ω) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat, show ∀ u : ℝ≥0∞, u ^ (2 : ℝ) = u ^ (2 : ℕ) from
    fun u => ENNReal.rpow_natCast u 2]

/-- The square-integral estimate uses the original measures and implies the L² seminorm bound. -/
theorem contourKernelIntegral_memLp_of_lintegral_square [SFinite ν]
    {K : X × Y → ℂ} (hK : Measurable K) {f : Y → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 ν)
    {C : ℝ} (hB : (∫⁻ x, ‖contourKernelIntegral ν K f x‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal C ^ (2 : ℕ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ν) :
    MemLp (contourKernelIntegral ν K f) 2 μ ∧
      eLpNorm (contourKernelIntegral ν K f) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 ν := by
  let g := contourKernelIntegral ν K f
  have hF : Measurable (fun p : X × Y => K p * f p.2) := hK.mul (hf.comp measurable_snd)
  have hg : StronglyMeasurable g := hF.stronglyMeasurable.integral_prod_right'
  have hLe : eLpNorm g 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 ν := by
    rw [eLpNorm_two_contour hg.aestronglyMeasurable, eLpNorm_two_contour hf₂.aestronglyMeasurable]
    have h := ENNReal.rpow_le_rpow hB (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul] at h
    have he : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
    rw [he, ENNReal.rpow_one] at h
    exact h
  exact ⟨hLe.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂.eLpNorm_lt_top), hLe⟩

variable {K : X × Y → ℂ} {C : ℝ}
variable (hInt : ∀ f : Lp ℂ 2 ν, ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) * f y) ν)
variable (hB : ∀ f : Lp ℂ 2 ν, MemLp (contourKernelIntegral ν K f) 2 μ ∧
  eLpNorm (contourKernelIntegral ν K f) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 ν)

private def contourKernelToLp (f : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  (hB f).1.toLp (contourKernelIntegral ν K f)

private lemma contourKernelToLp_ae (f : Lp ℂ 2 ν) :
    (contourKernelToLp hB f : X → ℂ) =ᵐ[μ] contourKernelIntegral ν K f :=
  (hB f).1.coeFn_toLp

include hInt in
private lemma contourKernelToLp_add (f g : Lp ℂ 2 ν) :
    contourKernelToLp hB (f + g) = contourKernelToLp hB f + contourKernelToLp hB g := by
  apply Lp.ext
  filter_upwards [contourKernelToLp_ae hB (f + g), contourKernelToLp_ae hB f,
    contourKernelToLp_ae hB g, Lp.coeFn_add (contourKernelToLp hB f) (contourKernelToLp hB g),
    hInt f, hInt g] with x hfg hf hg hsum hfInt hgInt
  rw [hfg, hsum, Pi.add_apply, hf, hg]
  unfold contourKernelIntegral
  rw [← integral_add hfInt hgInt]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, mul_add]

private lemma contourKernelToLp_smul (c : ℂ) (f : Lp ℂ 2 ν) :
    contourKernelToLp hB (c • f) = c • contourKernelToLp hB f := by
  apply Lp.ext
  filter_upwards [contourKernelToLp_ae hB (c • f), contourKernelToLp_ae hB f,
    Lp.coeFn_smul c (contourKernelToLp hB f)] with x hc hf hsum
  rw [hc, hsum, Pi.smul_apply, hf, smul_eq_mul]
  unfold contourKernelIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]
  ring

private lemma norm_contourKernelToLp_le (hC : 0 ≤ C) (f : Lp ℂ 2 ν) :
    ‖contourKernelToLp hB f‖ ≤ C * ‖f‖ := by
  rw [contourKernelToLp, Lp.norm_toLp, Lp.norm_def]
  have hTop : ENNReal.ofReal C * eLpNorm f 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  have hReal := ENNReal.toReal_mono hTop (hB f).2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hReal

/-- The bounded complex-linear operator whose entries are the original cross-contour integrals. -/
def boundedContourKernelCLM (hC : 0 ≤ C) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  (show Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ from
    { toFun := contourKernelToLp hB
      map_add' := contourKernelToLp_add hInt hB
      map_smul' := contourKernelToLp_smul hB }).mkContinuous C (norm_contourKernelToLp_le hB hC)

/-- The operator gives the literal Bochner integral almost everywhere on the receiving contour. -/
theorem boundedContourKernelCLM_ae (hC : 0 ≤ C) (f : Lp ℂ 2 ν) :
    (boundedContourKernelCLM hInt hB hC f : X → ℂ) =ᵐ[μ] contourKernelIntegral ν K f :=
  contourKernelToLp_ae hB f

/-- The integral estimate controls the operator norm. -/
theorem norm_boundedContourKernelCLM_le (hC : 0 ≤ C) :
    ‖boundedContourKernelCLM hInt hB hC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_contourKernelToLp_le hB hC)

end WP.Analysis.PainleveCauchyActual
