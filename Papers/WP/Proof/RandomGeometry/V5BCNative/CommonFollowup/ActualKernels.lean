import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.ComponentKernels
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! S-finite kernels built from the actual cell coproducts. Their images are
proved equal to the existing literal measure definitions; no normalization is
postulated when packaging these kernels. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

def criticalCellSumKernel : Kernel ℝ FiniteTree :=
  Kernel.sum (fun s : Shape => (sideCellKernel s).map (Sigma.mk s))

instance criticalCellSumKernel_sfinite : IsSFiniteKernel criticalCellSumKernel := by
  unfold criticalCellSumKernel
  infer_instance

theorem criticalCellSumKernel_apply (a : ℝ) : criticalCellSumKernel a = criticalTreeMeasure a := by
  rw [criticalCellSumKernel, Kernel.sum_apply, criticalTreeMeasure_eq_cells]
  apply congrArg Measure.sum
  funext s
  rw [Kernel.map_apply _ (WP.V5.BC.measurable_sigma_inclusion s), sideCellKernel_apply]

instance criticalTreeMeasure_sfinite (a : ℝ) : SFinite (criticalTreeMeasure a) := by
  rw [← criticalCellSumKernel_apply]
  infer_instance

def prefixCellSumKernel (h : ℕ) : Kernel ℝ (WP.V5.BC.PrefixSpace h) :=
  Kernel.sum (fun c : WP.V5.BC.PrefixIndex h =>
    (prefixComponentKernel c.val).map (fun x => (⟨c, x⟩ : WP.V5.BC.PrefixSpace h)))

instance prefixCellSumKernel_sfinite (h : ℕ) : IsSFiniteKernel (prefixCellSumKernel h) := by
  unfold prefixCellSumKernel
  infer_instance

theorem prefixCellSumKernel_apply (b : ℝ) (h : ℕ) :
    prefixCellSumKernel h b = WP.V5.BC.infinitePrefixMeasure b h := by
  rw [prefixCellSumKernel, Kernel.sum_apply, WP.V5.BC.infinitePrefixMeasure]
  apply congrArg Measure.sum
  funext c
  have hm : Measurable (fun x : WP.V5.BC.Coordinates (c.val.plug .nil) =>
      (⟨c, x⟩ : WP.V5.BC.PrefixSpace h)) := WP.V5.BC.measurable_sigma_inclusion c
  rw [Kernel.map_apply _ hm, prefixComponentKernel_apply]

instance infinitePrefixMeasure_sfinite (b : ℝ) (h : ℕ) :
    SFinite (WP.V5.BC.infinitePrefixMeasure b h) := by
  rw [← prefixCellSumKernel_apply]
  infer_instance

def mappedPrefixKernel (h : ℕ) : Kernel ℝ (PrefixData h) :=
  (prefixCellSumKernel h).map (legacyPrefixToData h)

instance mappedPrefixKernel_sfinite (h : ℕ) : IsSFiniteKernel (mappedPrefixKernel h) := by
  unfold mappedPrefixKernel
  infer_instance

theorem mappedPrefixKernel_apply (b : ℝ) (h : ℕ) :
    mappedPrefixKernel h b =
      (WP.V5.BC.infinitePrefixMeasure b h).map (legacyPrefixToData h) := by
  rw [mappedPrefixKernel, Kernel.map_apply _ (measurable_legacyPrefixToData h),
    prefixCellSumKernel_apply]

/-- The actual conditional critical child, with the split pair retained in
its output. This s-finite kernel has the SAME images as the previously proved
Giry-measurable attachSideTree function. -/
def attachSideKernel : Kernel (ℝ × ℝ) ((ℝ × ℝ) × FiniteTree) :=
  Kernel.id ×ₖ criticalCellSumKernel.comap Prod.fst measurable_fst

instance attachSideKernel_sfinite : IsSFiniteKernel attachSideKernel := by
  unfold attachSideKernel
  infer_instance

theorem attachSideKernel_apply (ab : ℝ × ℝ) :
    attachSideKernel ab = (criticalTreeMeasure ab.1).map (fun t => (ab, t)) := by
  rw [attachSideKernel, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply,
    criticalCellSumKernel_apply, Measure.dirac_prod]

end WP.V5.Brownian.BC.Common.Followup
