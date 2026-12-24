import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.HalfType
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.TerminalCone
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstHalfFactor.Factorization

/-! Earliest-cut product at every finite index. The parent frame is a
prefix observable; the child-root half-cone is a future observable. -/
noncomputable section
namespace WP.V5.Brownian.BC.FixedCutProduct
open Common Common.Followup RootCone SourceTail FirstHalfFactor MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal ProbabilityTheory


def earlierFree (h : ℕ) : Set (PrefixData (h+1)) := {p | NoEarlierCut h p}

lemma measurableSet_earlierFree (h : ℕ) : MeasurableSet (earlierFree h) := by
  unfold earlierFree NoEarlierCut
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hj
  have hj0 : Measurable (fun p : PrefixData (h+1) => p ⟨j,by omega⟩) := measurable_pi_apply _
  have hj1 : Measurable (fun p : PrefixData (h+1) => p ⟨j+1,by omega⟩) := measurable_pi_apply _
  exact ((measurableSet_le (measurable_snd.fst.snd.comp hj0) measurable_const).inter
    (measurableSet_le measurable_const
      ((measurable_snd.fst.fst.comp hj1).add
        (measurable_snd.fst.snd.comp hj1)))).compl

/-- This records the earliest cut of edge h. It reads steps through h+1,
hence h+2 stored steps, exactly as the original detector. -/
def earliestCutEvent (h : ℕ) : Set Trajectory :=
  {ω | NoEarlierCut h (takePrefix (h+1) ω) ∧
    continuationType (ω h)≤Real.pi/2 ∧
    Real.pi/2≤finiteType (ω (h+1))+continuationType (ω (h+1))}

lemma earliestCutEvent_eq (h : ℕ) : earliestCutEvent h =
    splitAt (h+1) ⁻¹' ((earlierFree h ×ˢ univ) ∩ terminalCone h halfType) := by
  ext ω
  simp only [earliestCutEvent,splitAt,earlierFree,terminalCone,halfType,
    trajectoryCone,closedStepCone,shiftBy,takePrefix,Fin.val_last,Nat.zero_add,
    mem_ofPred_eq,mem_preimage,mem_inter_iff,mem_prod,mem_univ,and_true]

lemma measurableSet_earliestCutEvent (h : ℕ) : MeasurableSet (earliestCutEvent h) := by
  rw [earliestCutEvent_eq]
  exact (((measurableSet_earlierFree h).prod MeasurableSet.univ).inter
    (measurableSet_terminalCone h halfType)).preimage (measurable_splitAt (h+1))

def earliestPrefixMeasure (h : ℕ) (θ : SpineType) : Measure (PrefixData (h+1)) :=
  (cutPrefixMeasure h θ halfType).restrict (earlierFree h)

/-- Whole future is the SAME π/2 Source independently of the weighted retained
prefix, on the actual earliest-cut event. Both measures are unnormalized.
No finite-time Markov or conditional-product fact is assumed. -/
theorem source_earliest_cut_product (S : SourceFamily) (h : ℕ) (θ : SpineType)
    (T : ClassicalSpineSource θ) :
    ((sourceTrajectoryLaw θ T).restrict (earliestCutEvent h)).map (splitAt (h+1)) =
      (earliestPrefixMeasure h θ).prod (sourceTrajectoryLaw halfType (S halfType)) := by
  have hp : IsProbabilityMeasure (prefixMeasure (h+1) θ.val) := prefixMeasure_probability θ T _
  let : SFinite (prefixMeasure (h+1) θ.val) := probability_sfinite _ hp
  let : SFinite (cutPrefixMeasure h θ halfType) := by unfold cutPrefixMeasure;infer_instance
  have hν : IsProbabilityMeasure (sourceTrajectoryLaw halfType (S halfType)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S halfType).isProbability
  rw [earliestPrefixMeasure,Measure.restrict_prod_eq_prod_univ,
    ←source_fixed_cone_product S h θ halfType T,
    Measure.restrict_restrict ((measurableSet_earlierFree h).prod MeasurableSet.univ),
    Measure.restrict_map (measurable_splitAt (h+1))
      (((measurableSet_earlierFree h).prod MeasurableSet.univ).inter
        (measurableSet_terminalCone h halfType)),←earliestCutEvent_eq]

end WP.V5.Brownian.BC.FixedCutProduct
