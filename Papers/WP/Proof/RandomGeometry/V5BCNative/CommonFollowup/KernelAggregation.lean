import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.ActualKernels
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.HeadComponents

/-! Aggregation of the actual finite-sibling and remaining-prefix kernels.
All sums are over the actual countable shape/context carriers. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

def tailCellMap (h : ℕ) (c : WP.V5.BC.PrefixIndex h)
    (x : WP.V5.BC.Coordinates (c.val.plug .nil)) : PrefixData h :=
  legacyPrefixToData h ⟨c, x⟩

theorem measurable_tailCellMap (h : ℕ) (c : WP.V5.BC.PrefixIndex h) :
    Measurable (tailCellMap h c) :=
  (measurable_legacyPrefixToData h).comp (WP.V5.BC.measurable_sigma_inclusion c)

def tailCellMappedKernel (h : ℕ) (c : WP.V5.BC.PrefixIndex h) :=
  (prefixComponentKernel c.val).map (tailCellMap h c)

instance tailCellMappedKernel_sfinite (h : ℕ) (c : WP.V5.BC.PrefixIndex h) :
    IsSFiniteKernel (tailCellMappedKernel h c) := by
  unfold tailCellMappedKernel
  infer_instance

theorem mappedPrefixKernel_eq_sum (h : ℕ) :
    mappedPrefixKernel h = Kernel.sum (tailCellMappedKernel h) := by
  apply Kernel.ext
  intro b
  rw [mappedPrefixKernel_apply, WP.V5.BC.infinitePrefixMeasure,
    Measure.map_sum (measurable_legacyPrefixToData h).aemeasurable, Kernel.sum_apply]
  apply congrArg Measure.sum
  funext c
  rw [tailCellMappedKernel, Kernel.map_apply _ (measurable_tailCellMap h c),
    prefixComponentKernel_apply]
  exact Measure.map_map (measurable_legacyPrefixToData h) (WP.V5.BC.measurable_sigma_inclusion c)

def commonBranchesKernel (h : ℕ) : Kernel (ℝ × ℝ) (FiniteTree × PrefixData h) :=
  criticalCellSumKernel.comap Prod.fst measurable_fst ×ₖ
    (mappedPrefixKernel h).comap Prod.snd measurable_snd

instance commonBranchesKernel_sfinite (h : ℕ) : IsSFiniteKernel (commonBranchesKernel h) := by
  unfold commonBranchesKernel
  infer_instance

def cellPairMap (h : ℕ) (s : Shape) (c : WP.V5.BC.PrefixIndex h) :
    (WP.V5.BC.Coordinates s × WP.V5.BC.Coordinates (c.val.plug .nil)) →
      FiniteTree × PrefixData h :=
  Prod.map (Sigma.mk s) (tailCellMap h c)

theorem measurable_cellPairMap (h : ℕ) (s : Shape) (c : WP.V5.BC.PrefixIndex h) :
    Measurable (cellPairMap h s c) :=
  (WP.V5.BC.measurable_sigma_inclusion s).prodMap (measurable_tailCellMap h c)

def mappedBranchComponentKernel (h : ℕ) (s : Shape) (c : WP.V5.BC.PrefixIndex h) :=
  (branchCoordinatesKernel s c.val).map (cellPairMap h s c)

instance mappedBranchComponentKernel_sfinite (h : ℕ) (s : Shape) (c : WP.V5.BC.PrefixIndex h) :
    IsSFiniteKernel (mappedBranchComponentKernel h s c) := by
  unfold mappedBranchComponentKernel
  infer_instance

/-- Product of the actual two countable coproducts, before any probability
normalization. No side shapes or terminal contexts are suppressed. -/
theorem commonBranchesKernel_eq_sum (h : ℕ) :
    commonBranchesKernel h = Kernel.sum (fun d : Shape × WP.V5.BC.PrefixIndex h =>
      mappedBranchComponentKernel h d.1 d.2) := by
  apply Kernel.ext
  intro ab
  rw [commonBranchesKernel, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
    criticalCellSumKernel, Kernel.sum_apply, mappedPrefixKernel_eq_sum, Kernel.sum_apply,
    Measure.prod_sum_left]
  simp_rw [Measure.prod_sum_right]
  rw [Measure.sum_sum, Kernel.sum_apply]
  apply congrArg Measure.sum
  funext d
  rcases d with ⟨s, c⟩
  have hs : Measurable (Sigma.mk s : Coordinates s → FiniteTree) :=
    WP.V5.BC.measurable_sigma_inclusion s
  have ht := measurable_tailCellMap h c
  rw [Kernel.map_apply _ hs, tailCellMappedKernel, Kernel.map_apply _ ht,
    sideCellKernel_apply, prefixComponentKernel_apply,
    mappedBranchComponentKernel, Kernel.map_apply _ (measurable_cellPairMap h s c),
    branchCoordinatesKernel_apply]
  haveI : SFinite (sideCellComponent ab.1 s) := by
    rw [← sideCellKernel_apply]
    infer_instance
  haveI : SFinite (WP.V5.BC.infinitePrefixComponent ab.2 c.val) := by
    rw [← prefixComponentKernel_apply]
    infer_instance
  exact Measure.map_prod_map _ _ hs ht

end WP.V5.Brownian.BC.Common.Followup
