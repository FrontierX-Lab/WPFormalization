import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.HeadNormalForm
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! The generated common-head law is exactly the original Markov bind.
All variable maps are packaged using the proved actual s-finite kernels. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

def appendStep (h : ℕ) (q : SpineStep × PrefixData h) : PrefixData (h + 1) := Fin.cons q.1 q.2

theorem measurable_appendStep (h : ℕ) : Measurable (appendStep h) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_continuationType : Measurable continuationType := by
  change Measurable (fun s : SpineStep => s.2.1.2)
  exact measurable_snd.fst.snd

def tailKernel (h : ℕ) : Kernel SpineStep (PrefixData h) :=
  (mappedPrefixKernel h).comap continuationType measurable_continuationType

instance tailKernel_sfinite (h : ℕ) : IsSFiniteKernel (tailKernel h) := by
  unfold tailKernel
  infer_instance

def appendKernel (h : ℕ) : Kernel SpineStep (PrefixData (h + 1)) :=
  ((Kernel.id : Kernel SpineStep SpineStep) ×ₖ tailKernel h).map (appendStep h)

instance appendKernel_sfinite (h : ℕ) : IsSFiniteKernel (appendKernel h) := by
  unfold appendKernel
  infer_instance

theorem appendKernel_apply (h : ℕ) (s : SpineStep) :
    appendKernel h s =
      ((WP.V5.BC.infinitePrefixMeasure (continuationType s) h).map (legacyPrefixToData h)).map
        (fun p : PrefixData h => (Fin.cons s p : PrefixData (h + 1))) := by
  rw [appendKernel, Kernel.map_apply _ (measurable_appendStep h), Kernel.prod_apply,
    Kernel.id_apply, tailKernel, Kernel.comap_apply, mappedPrefixKernel_apply, Measure.dirac_prod]
  rw [Measure.map_map (measurable_appendStep h) measurable_prodMk_left]
  rfl

/-- Direct Fubini evaluation of the common-head normal form. -/
theorem normalform_integral (θ : ℝ) (h : ℕ) (f : PrefixData (h + 1) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(commonHeadMeasure θ h).map (commonHeadCode h) =
      ∫⁻ b : Bool, ∫⁻ ab : ℝ × ℝ, ∫⁻ t : FiniteTree, ∫⁻ p : PrefixData h,
        f (Fin.cons (b, (ab, t)) p) ∂(mappedPrefixKernel h ab.2)
          ∂(criticalTreeMeasure ab.1) ∂(splitAngleMeasure θ) ∂Measure.count := by
  have hF : Measurable (fun q : CommonHead h => f (commonHeadCode h q)) :=
    hf.comp (measurable_commonHeadCode h)
  rw [lintegral_map hf (measurable_commonHeadCode h), commonHeadMeasure,
    lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro b
  have hFb : Measurable (fun q : (ℝ × ℝ) × FiniteTree × PrefixData h =>
      f (Fin.cons (b, (q.1, q.2.1)) q.2.2)) := hF.comp measurable_prodMk_left
  change (∫⁻ q, f (Fin.cons (b, (q.1, q.2.1)) q.2.2)
    ∂(splitAngleMeasure θ ⊗ₘ commonBranchesKernel h)) = _
  rw [Measure.lintegral_compProd hFb]
  apply lintegral_congr
  intro ab
  rw [commonBranchesKernel, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
    criticalCellSumKernel_apply]
  have hFtp : Measurable (fun q : FiniteTree × PrefixData h =>
      f (Fin.cons (b, (ab, q.1)) q.2)) := hFb.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hFtp.aemeasurable]

/-- Direct Giry/Markov evaluation gives exactly the same fourfold integral. -/
theorem markov_bind_integral (θ : ℝ) (h : ℕ) (f : PrefixData (h + 1) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂((spineStepMeasure θ).bind (fun s =>
      ((WP.V5.BC.infinitePrefixMeasure (continuationType s) h).map (legacyPrefixToData h)).map
        (fun p : PrefixData h => (Fin.cons s p : PrefixData (h + 1))))) =
      ∫⁻ b : Bool, ∫⁻ ab : ℝ × ℝ, ∫⁻ t : FiniteTree, ∫⁻ p : PrefixData h,
        f (Fin.cons (b, (ab, t)) p) ∂(mappedPrefixKernel h ab.2)
          ∂(criticalTreeMeasure ab.1) ∂(splitAngleMeasure θ) ∂Measure.count := by
  have heq : (fun s : SpineStep =>
      ((WP.V5.BC.infinitePrefixMeasure (continuationType s) h).map (legacyPrefixToData h)).map
        (fun p : PrefixData h => (Fin.cons s p : PrefixData (h + 1)))) =
        fun s => appendKernel h s := funext (fun s => (appendKernel_apply h s).symm)
  rw [heq, Measure.lintegral_bind (appendKernel h).measurable.aemeasurable hf.aemeasurable]
  let G : SpineStep → ℝ≥0∞ := fun s => ∫⁻ p, f (Fin.cons s p) ∂tailKernel h s
  have hG : Measurable G :=
    Measurable.lintegral_kernel_prod_right (κ := tailKernel h) (hf.comp (measurable_appendStep h))
  have hval (s : SpineStep) : ∫⁻ p, f p ∂appendKernel h s = G s := by
    have hc : Measurable (fun p : PrefixData h => (Fin.cons s p : PrefixData (h + 1))) :=
      (measurable_appendStep h).comp (measurable_const.prodMk measurable_id)
    rw [appendKernel_apply, lintegral_map hf hc]
    rw [← mappedPrefixKernel_apply]
    rfl
  simp_rw [hval]
  rw [spineStepMeasure, Measure.prod_def,
    Measure.lintegral_bind (measurable_of_countable _).aemeasurable hG.aemeasurable]
  apply lintegral_congr
  intro b
  have hb : Measurable (Prod.mk b : ((ℝ × ℝ) × FiniteTree) → SpineStep) := measurable_prodMk_left
  have hGb : Measurable (fun q : (ℝ × ℝ) × FiniteTree => G (b, q)) := hG.comp hb
  rw [lintegral_map hG hb,
    Measure.lintegral_bind measurable_attachSideTree.aemeasurable hGb.aemeasurable]
  apply lintegral_congr
  intro ab
  have hab : Measurable (fun t : FiniteTree => (ab, t)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hGb hab]
  rfl

/-- No probability normalization was assumed in either calculation. -/
theorem normalform_eq_markov_bind (θ : ℝ) (h : ℕ) :
    (commonHeadMeasure θ h).map (commonHeadCode h) =
      (spineStepMeasure θ).bind (fun s =>
        ((WP.V5.BC.infinitePrefixMeasure (continuationType s) h).map (legacyPrefixToData h)).map
          (fun p : PrefixData h => (Fin.cons s p : PrefixData (h + 1)))) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [normalform_integral θ h f hf, markov_bind_integral θ h f hf]

end WP.V5.Brownian.BC.Common.Followup
