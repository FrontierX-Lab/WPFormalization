import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalManyToOne
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalSpineLength
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootOrder

/-! The true angular black-step law is the one-step measure of the original
finite ordinary physical ancestry count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CutRootComparison WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

private def markedPhysicalLength (p : PatchShape) (j : BlackOffspringPort p) : ℕ :=
  match j.val.val with
  | .inl _ => 0
  | .inr k => (nodeAddress p.shape (embedLeafNode p.shape k)).length

private theorem markedPhysicalLength_rootSlot (p : OrdinaryRootTag)
    (j : OrdinaryRootBlackSlot p.1 p.2) :
    markedPhysicalLength (ordinaryRootTagPatch p) (ordinaryRootOutgoingBlackPortEquiv p j) =
      (nodeAddress p.1 (embedLeafNode p.1 j.val)).length := by
  unfold markedPhysicalLength
  rw [ordinaryRootOutgoingBlackPortEquiv_apply_val]
  rfl

private theorem markedPhysicalLength_patchIntegral (p : PatchShape) (f : ℕ → ℝ≥0∞) :
    (∫⁻ d, f (actualBlackMutantPhysicalEdgeLength d) ∂patchWeight p •
        ((patchCellMeasure p).prod Measure.count).map (Sigma.mk p)) =
      patchWeight p * patchAngularVolume p *
        ∑ j : BlackOffspringPort p, f (markedPhysicalLength p j) := by
  let F (j : BlackOffspringPort p) := f (markedPhysicalLength p j)
  have hF : Measurable F := measurable_of_countable _
  have hG : Measurable (fun d => f (actualBlackMutantPhysicalEdgeLength d)) :=
    (measurable_of_countable f).comp measurable_actualBlackMutantPhysicalEdgeLength
  rw [lintegral_smul_measure,lintegral_map hG (WP.V5.BC.measurable_sigma_inclusion p),smul_eq_mul]
  have hRead (a : Coordinates p.shape × BlackOffspringPort p) :
      actualBlackMutantPhysicalEdgeLength ⟨p,a⟩ = markedPhysicalLength p a.2 := by
    unfold actualBlackMutantPhysicalEdgeLength markedPhysicalLength
    cases a.2.val.val <;> rfl
  simp_rw [hRead]
  change patchWeight p * (∫⁻ z : Coordinates p.shape × BlackOffspringPort p,
    F z.2 ∂(patchCellMeasure p).prod Measure.count) = _
  have hTonelli : (∫⁻ z : Coordinates p.shape × BlackOffspringPort p,
      F z.2 ∂(patchCellMeasure p).prod Measure.count) =
      ∫⁻ _ : Coordinates p.shape, (∫⁻ j, F j ∂Measure.count) ∂patchCellMeasure p :=
    lintegral_prod (μ := patchCellMeasure p) (ν := Measure.count)
      (fun z => F z.2) (hF.comp measurable_snd).aemeasurable
  rw [hTonelli]
  change patchWeight p * (∫⁻ _ : Coordinates p.shape,
    (∫⁻ j, F j ∂Measure.count) ∂patchCellMeasure p) = _
  rw [lintegral_const,lintegral_count' hF,tsum_fintype,patchAngularVolume]
  change patchWeight p * ((∑ j, F j) * patchCellMeasure p univ) =
    patchWeight p * patchCellMeasure p univ * (∑ j, F j)
  ac_rfl

/-- The one-step mass uses the actual original size-biased angular patch
with its literal marked physical child. -/
theorem actualOrdinaryPhysicalOneStepMass_eq_blackMutant (f : ℕ → ℝ≥0∞) :
    actualOrdinaryPhysicalOneStepMass f =
      ∫⁻ d, f (actualBlackMutantPhysicalEdgeLength d) ∂blackMutantRootMeasure := by
  classical
  rw [blackMutantRootMeasure,lintegral_sum_measure]
  let W (p : PatchShape) := patchWeight p * patchAngularVolume p *
    ∑ j : BlackOffspringPort p, f (markedPhysicalLength p j)
  have hAt (p : PatchShape) :
      (∫⁻ d, f (actualBlackMutantPhysicalEdgeLength d) ∂(if RootPortRed p then 0 else
        patchWeight p • ((patchCellMeasure p).prod Measure.count).map (Sigma.mk p))) =
      if ¬ RootPortRed p then W p else 0 := by
    by_cases hp : RootPortRed p
    · simp [hp]
    · simpa only [hp,ite_false,not_false_eq_true,ite_true,W] using
        markedPhysicalLength_patchIntegral p f
  simp_rw [hAt]
  let S : Set PatchShape := {p | ¬ RootPortRed p}
  have hSub : (∑' p : S, W p.val) = ∑' p : PatchShape, if ¬ RootPortRed p then W p else 0 := by
    rw [tsum_subtype S W]
    apply tsum_congr
    intro p
    by_cases h : ¬ RootPortRed p <;> simp [S,Set.indicator,h]
  have hTags : (∑' p : OrdinaryRootTag, W (ordinaryRootTagPatch p)) = ∑' p : S, W p.val := by
    change _ = ∑' p : {p : PatchShape // ¬ RootPortRed p}, W p.val
    simpa only [ordinaryRootNonRedPatchEquiv_apply_val] using
      (ordinaryRootNonRedPatchEquiv.tsum_eq
        (fun p : {p : PatchShape // ¬ RootPortRed p} => W p.val))
  rw [← hSub,← hTags]
  apply tsum_congr
  intro p
  change (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) *
    (∑ j : OrdinaryRootBlackSlot p.1 p.2, f (nodeAddress p.1 (embedLeafNode p.1 j.val)).length) =
    W (ordinaryRootTagPatch p)
  unfold W
  congr 1
  simpa only [markedPhysicalLength_rootSlot] using
    (ordinaryRootOutgoingBlackPortEquiv p).sum_comp
      (fun j => f (markedPhysicalLength (ordinaryRootTagPatch p) j))

/-- The full weighted generation law of the true finite original tree
is the power of the exact original marked-edge expectation. -/
theorem actualOrdinaryPhysicalGenerationWeight_eq_blackMutant (f : ℕ → ℝ≥0∞) (h : ℕ) :
    (∫⁻ t, actualOrdinaryPhysicalGenerationWeight f h t ∂criticalTreeMeasure (Real.pi / 2)) =
      (∫⁻ d, f (actualBlackMutantPhysicalEdgeLength d) ∂blackMutantRootMeasure)^h := by
  rw [actualOrdinaryPhysicalGenerationWeight_integral,
    actualOrdinaryPhysicalOneStepMass_eq_blackMutant]

end WP.V5.Brownian.BC.OrdinaryOffspring
