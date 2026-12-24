import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelAggregation

/-! Full head/cell aggregation on a fixed common carrier. The result is an
actual measure normal form, not a probabilistic identification assumption. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

abbrev CommonHead (h : ℕ) := Bool × (ℝ × ℝ) × FiniteTree × PrefixData h

def commonHeadCode (h : ℕ) (q : CommonHead h) : PrefixData (h + 1) :=
  Fin.cons (q.1, (q.2.1, q.2.2.1)) q.2.2.2

theorem measurable_commonHeadCode (h : ℕ) : Measurable (commonHeadCode h) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  · exact (measurable_pi_apply j).comp measurable_snd.snd.snd

instance splitAngleMeasure_sfinite (θ : ℝ) : SFinite (splitAngleMeasure θ) := by
  unfold splitAngleMeasure
  infer_instance

def commonHeadMeasure (θ : ℝ) (h : ℕ) : Measure (CommonHead h) :=
  (Measure.count : Measure Bool).prod (splitAngleMeasure θ ⊗ₘ commonBranchesKernel h)

instance commonHeadMeasure_sfinite (θ : ℝ) (h : ℕ) : SFinite (commonHeadMeasure θ h) := by
  unfold commonHeadMeasure
  infer_instance

/-- A generated concrete cell is the same common-head event after inserting
its actual sibling and tail coordinates, with no change in its angle law. -/
theorem component_head_normalform (θ : ℝ) (h : ℕ) (b : Bool) (s : Shape)
    (c : WP.V5.BC.PrefixIndex h) :
    (branchIntegratedMeasure θ s c.val).map (headPrefixCode h b s c) =
      ((splitAngleMeasure θ ⊗ₘ mappedBranchComponentKernel h s c).map (Prod.mk b)).map
        (commonHeadCode h) := by
  have he := measurable_cellPairMap h s c
  have hm : Measurable (Prod.map (id : (ℝ × ℝ) → (ℝ × ℝ)) (cellPairMap h s c)) := measurable_id.prodMap he
  have hb : Measurable (Prod.mk b : ((ℝ × ℝ) × FiniteTree × PrefixData h) → CommonHead h) :=
    measurable_prodMk_left
  rw [mappedBranchComponentKernel, Measure.compProd_map he,
    Measure.map_map hb hm, Measure.map_map (measurable_commonHeadCode h) (hb.comp hm)]
  apply congrArg (fun f => (branchIntegratedMeasure θ s c.val).map f)
  funext q
  rfl

/-- Count on the two orientations, not half-count or an unrelated Bernoulli law. -/
theorem countBool_prod_eq_sum_maps {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] :
    (Measure.count : Measure Bool).prod μ =
      Measure.sum (fun b : Bool => μ.map (Prod.mk b)) := by
  rw [Measure.count, Measure.prod_sum_left]
  apply congrArg Measure.sum
  funext b
  exact Measure.dirac_prod b

/-- Exact reassembly of both countable cell coproducts inside the head kernel. -/
theorem commonHeadMeasure_eq_sum (θ : ℝ) (h : ℕ) :
    commonHeadMeasure θ h = Measure.sum (fun d : Bool × Shape × WP.V5.BC.PrefixIndex h =>
      (splitAngleMeasure θ ⊗ₘ mappedBranchComponentKernel h d.2.1 d.2.2).map (Prod.mk d.1)) := by
  rw [commonHeadMeasure, countBool_prod_eq_sum_maps, commonBranchesKernel_eq_sum,
    Measure.compProd_sum_right]
  simp_rw [Measure.map_sum measurable_prodMk_left.aemeasurable]
  rw [Measure.sum_sum]

/-- The full actual prefix density has now been disintegrated and reassembled
as a common split/finite-child/remaining-prefix generating measure. -/
theorem mappedInfinitePrefix_normalform (θ : SpineType) (h : ℕ) :
    (WP.V5.BC.infinitePrefixMeasure θ.val (h + 1)).map (legacyPrefixToData (h + 1)) =
      (commonHeadMeasure θ.val h).map (commonHeadCode h) := by
  rw [mappedInfinitePrefix_components, commonHeadMeasure_eq_sum,
    Measure.map_sum (measurable_commonHeadCode h).aemeasurable]
  apply congrArg Measure.sum
  funext d
  rcases d with ⟨b, s, c⟩
  exact component_head_normalform θ.val h b s c

end WP.V5.Brownian.BC.Common.Followup
