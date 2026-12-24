import Papers.WP.Proof.Analysis.Painleve.GIKM.BoundedContourKernel
import Mathlib.MeasureTheory.Function.L2Space

/-! Cauchy integrals on separated contours with product majorants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open MeasureTheory Filter
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite ν]

/-- The product of the two L² weights gives a finite operator norm bound. -/
def productContourBound (μ : Measure X) (ν : Measure Y) (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  (eLpNorm u 2 μ * eLpNorm v 2 ν).toReal

omit [SFinite ν] in
private lemma integral_enorm_mul_le_two {v : Y → ℝ} {f : Y → ℂ}
    (hv : MemLp v 2 ν) (hf : MemLp f 2 ν) :
    (∫⁻ y, ‖v y‖ₑ * ‖f y‖ₑ ∂ν) ≤ eLpNorm v 2 ν * eLpNorm f 2 ν := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
    hv.aestronglyMeasurable.enorm hf.aestronglyMeasurable.enorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simpa only [Pi.mul_apply, ENNReal.toReal_ofNat] using h

private lemma contourKernelIntegral_product_bound {K : X × Y → ℂ}
    (hK : Measurable K) {u : X → ℝ} {v : Y → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 ν)
    (hB : ∀ x y, ‖K (x, y)‖ ≤ ‖u x‖ * ‖v y‖) (f : Lp ℂ 2 ν) :
    (∀ x, Integrable (fun y => K (x, y) * f y) ν) ∧
      MemLp (contourKernelIntegral ν K f) 2 μ ∧
      eLpNorm (contourKernelIntegral ν K f) 2 μ ≤
        ENNReal.ofReal (productContourBound μ ν u v) * eLpNorm f 2 ν := by
  have hf := Lp.memLp f
  have hMeas := (Lp.stronglyMeasurable f).measurable
  have hF : Measurable (fun p : X × Y => K p * f p.2) := hK.mul (hMeas.comp measurable_snd)
  let g := contourKernelIntegral ν K f
  have hg : StronglyMeasurable g := hF.stronglyMeasurable.integral_prod_right'
  have hInt (x : X) : Integrable (fun y => K (x, y) * f y) ν := by
    have hMx : Measurable (fun y => K (x, y) * f y) :=
      hF.comp (measurable_const.prodMk measurable_id)
    apply ((hv.norm.integrable_mul hf.norm).const_mul ‖u x‖).mono' hMx.aestronglyMeasurable
    exact .of_forall fun y => by
      simp only [norm_mul, Pi.mul_apply, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB x y) (norm_nonneg _)
  let M := (eLpNorm v 2 ν * eLpNorm f 2 ν).toReal
  have hM : ‖M‖ₑ = eLpNorm v 2 ν * eLpNorm f 2 ν := by
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top hv.eLpNorm_ne_top hf.eLpNorm_ne_top)]
  have hPoint (x : X) : ‖g x‖ₑ ≤ ‖(M • u) x‖ₑ := by
    calc
      _ ≤ ∫⁻ y, ‖K (x, y) * f y‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ‖u x‖ₑ * (‖v y‖ₑ * ‖f y‖ₑ) ∂ν := by
        apply lintegral_mono
        intro y
        have h := (enorm_le_iff_norm_le).mpr (show ‖K (x, y)‖ ≤ ‖u x * v y‖ by
          simpa only [norm_mul] using hB x y)
        change ‖K (x, y) * f y‖ₑ ≤ ‖u x‖ₑ * (‖v y‖ₑ * ‖f y‖ₑ)
        rw [enorm_mul] at h ⊢
        exact (mul_le_mul_left h _).trans_eq (mul_assoc _ _ _)
      _ = ‖u x‖ₑ * (∫⁻ y, ‖v y‖ₑ * ‖f y‖ₑ ∂ν) := by
        have hm : AEMeasurable (fun y => ‖v y‖ₑ * ‖f y‖ₑ) ν :=
          hv.aestronglyMeasurable.enorm.mul hMeas.enorm.aemeasurable
        exact lintegral_const_mul'' _ hm
      _ ≤ ‖u x‖ₑ * (eLpNorm v 2 ν * eLpNorm f 2 ν) :=
        mul_le_mul_right (integral_enorm_mul_le_two hv hf) _
      _ = _ := by rw [Pi.smul_apply, enorm_smul, hM, mul_comm]
  have hBound : ENNReal.ofReal (productContourBound μ ν u v) = eLpNorm u 2 μ * eLpNorm v 2 ν :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top)
  have hLe : eLpNorm g 2 μ ≤ ENNReal.ofReal (productContourBound μ ν u v) * eLpNorm f 2 ν := by
    have h := eLpNorm_mono_enorm (μ := μ) (p := (2 : ℝ≥0∞)) hg.aestronglyMeasurable hPoint
    rw [eLpNorm_const_smul, hM] at h
    simpa only [hBound, mul_assoc, mul_left_comm, mul_comm] using h
  exact ⟨hInt, hLe.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), hLe⟩

/-- The literal bounded Cauchy operator for two contours with a product majorant. -/
def productBoundContourKernelCLM {K : X × Y → ℂ} (hK : Measurable K)
    {u : X → ℝ} {v : Y → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 ν)
    (hB : ∀ x y, ‖K (x, y)‖ ≤ ‖u x‖ * ‖v y‖) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  boundedContourKernelCLM (C := productContourBound μ ν u v)
    (fun f => .of_forall (contourKernelIntegral_product_bound hK hu hv hB f).1)
    (fun f => (contourKernelIntegral_product_bound hK hu hv hB f).2) ENNReal.toReal_nonneg

/-- The operator evaluates to the original Bochner integral almost everywhere. -/
theorem productBoundContourKernelCLM_ae {K : X × Y → ℂ} (hK : Measurable K)
    {u : X → ℝ} {v : Y → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 ν)
    (hB : ∀ x y, ‖K (x, y)‖ ≤ ‖u x‖ * ‖v y‖) (f : Lp ℂ 2 ν) :
    (productBoundContourKernelCLM hK hu hv hB f : X → ℂ) =ᵐ[μ] contourKernelIntegral ν K f :=
  boundedContourKernelCLM_ae _ _ _ f

/-- The two original majorants bound the operator norm. -/
theorem norm_productBoundContourKernelCLM_le {K : X × Y → ℂ} (hK : Measurable K)
    {u : X → ℝ} {v : Y → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 ν)
    (hB : ∀ x y, ‖K (x, y)‖ ≤ ‖u x‖ * ‖v y‖) :
    ‖productBoundContourKernelCLM hK hu hv hB‖ ≤ productContourBound μ ν u v :=
  norm_boundedContourKernelCLM_le _ _ _

end WP.Analysis.PainleveCauchyActual
