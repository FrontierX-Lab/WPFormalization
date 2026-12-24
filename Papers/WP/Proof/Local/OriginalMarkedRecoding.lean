import Papers.WP.Proof.Local.OriginalMarkedConvergence

/-! Keep the same physical root in the strict path law and in its small-angle exception. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry OrdinaryOffspring.MarkedSpatialShape
open Common.Followup WPQStarClassCoupling WP.V5.Brownian.TangentCoding Metric

local instance strictPathSpace : MeasurableSpace C(I, ℝ) := borel _
local instance strictPathBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

def fullTree (k : ℕ) (z : FiniteForestSeed × Fin (k + 2)) :=
  forestRerootTree z.1 z.2.val

theorem fullTree_readout (k : ℕ) :
    fullTree k = forgetMark ∘ (Prod.fst ∘ cyclicForestReadout (k + 1)) := by
  funext z
  exact (forestRerootTree_underlying z.1 z.2.val).symm

theorem measurable_fullTree (k : ℕ) : Measurable (fullTree k) := by
  rw [fullTree_readout]
  exact measurable_forgetMark.comp (measurable_cyclicForestReadout _).fst

def fullRootLaw (k : ℕ) :=
  (finiteConditionedForestLaw (k + 2)).prod (uniformForestCycle (k + 1))

theorem fullTree_law (k : ℕ) :
    (fullRootLaw k).map (fullTree k) = fixedSizeTreeMeasure 0 (k + 1) := by
  rw [fullTree_readout,fullRootLaw,← Measure.map_map measurable_forgetMark
    (measurable_fst.comp (measurable_cyclicForestReadout _)),physicalMarkLaw,
    markedCodeLaw_forget]

def fullPair (k : ℕ) := childPath k ∘ fullTree k

theorem measurable_fullPair (k : ℕ) : Measurable (fullPair k) :=
  (measurable_childPath k).comp (measurable_fullTree k)

def strictPairLaw (k : ℕ) : ProbabilityMeasure ContourPair :=
  (strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k)).map (fun t => childPath k t.val)

theorem strictPair_map (k : ℕ) :
    (fullRootLaw k).map (fullPair k) = (strictPairLaw k).toMeasure := by
  rw [fullPair,← Measure.map_map (measurable_childPath k) (measurable_fullTree k),
    fullTree_law,← strictFiniteBCTreeLaw_map_val _ (Nat.succ_pos k),
    Measure.map_map (measurable_childPath k) measurable_subtype_coe]
  rfl

def angleLoss (k : ℕ) : Set (FiniteForestSeed × Fin (k + 2)) :=
  fullTree k ⁻¹' originalContourSmallAngleEvent (originalContourAngleCutoff (k + 1))

theorem measurableSet_angleLoss (k : ℕ) : MeasurableSet (angleLoss k) :=
  (measurable_fullTree k) (measurableSet_originalContourSmallAngleEvent _)

theorem angleLoss_vanishes :
    Tendsto (fun k => (fullRootLaw k).real (angleLoss k)) atTop (𝓝 0) := by
  refine (original_fixedSize_small_angle_vanishes.comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun k => ?_)
  rw [Function.comp_apply,measureReal_def,← fullTree_law,Measure.map_apply
    (measurable_fullTree _) (measurableSet_originalContourSmallAngleEvent _)]
  rfl

end WP.V5.Brownian.BC.FiniteForestCoding
