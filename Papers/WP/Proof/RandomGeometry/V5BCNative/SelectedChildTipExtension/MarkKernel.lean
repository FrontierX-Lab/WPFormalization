import Papers.WP.Proof.RandomGeometry.V5BCNative.ResidualChildPrefixKernel.Cemetery
import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildJoint.Conditional

/-! Add only the auxiliary uniform nonroot tip to the ACTUAL recorded child.
Original root decoration, original child tree and real cemetery are kept. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedChildTipExtension
open Common Common.Followup VertexRoot StarFactor ChildLaw SelectedChildJoint
open ResidualChildPrefixKernel MeasureTheory ProbabilityTheory Set

instance unmarkedTag_standardBorel : StandardBorelSpace (Unit ⊕ FiniteTree) :=
  RootTV.sum_standardBorel

instance markedCemetery_standardBorel : StandardBorelSpace MarkedCemetery :=
  RootTV.sum_standardBorel

lemma attachUniformTip_probability (t : FiniteTree) :
    IsProbabilityMeasure (Geometry.attachUniformTip t) := by
  let : IsProbabilityMeasure (uniformTip t.1) := by rw [←legacy_uniformTip];infer_instance
  have hm : Measurable (fun i : Fin t.1.numLeaves => (⟨t.1,(t.2,i)⟩ : MarkedFiniteTree)) :=
    (WP.V5.BC.measurable_sigma_inclusion t.1).comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

def recordedTipKernel : Kernel JointCemetery MarkedCemetery where
  toFun := Sum.elim (fun _ => Measure.dirac (Sum.inl ()))
    (fun q => (Geometry.attachUniformTip q.2).map Sum.inr)
  measurable' := measurable_const.sumElim
    ((Measure.measurable_map Sum.inr measurable_inr).comp
      (Geometry.measurable_attachUniformTip.comp measurable_snd))

instance recordedTipKernel_markov : IsMarkovKernel recordedTipKernel := by
  constructor
  intro q
  cases q with
  | inl _ => change IsProbabilityMeasure (Measure.dirac (Sum.inl () : MarkedCemetery));infer_instance
  | inr q =>
    let := attachUniformTip_probability q.2
    exact (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).mpr inferInstance

def unmarkedTag : MarkedCemetery → Unit ⊕ FiniteTree := Sum.map id forgetTip

def selectedChildTag : JointCemetery → Unit ⊕ FiniteTree := Sum.map id Prod.snd

theorem measurable_unmarkedTag : Measurable unmarkedTag :=
  measurable_id.sumMap measurable_forgetTip

theorem measurable_selectedChildTag : Measurable selectedChildTag :=
  measurable_id.sumMap measurable_snd

/-- Erasing only the added tip gives the SAME actually selected finite
child, or the SAME cemetery tag. No new tree is sampled by this erasure. -/
theorem actual_recordedTipKernel_unmark (q : JointCemetery) :
    (recordedTipKernel q).map unmarkedTag=Measure.dirac (selectedChildTag q) := by
  cases q with
  | inl _ =>
    change (Measure.dirac (Sum.inl () : MarkedCemetery)).map unmarkedTag=_
    exact Measure.map_dirac' measurable_unmarkedTag _
  | inr q =>
    change ((Geometry.attachUniformTip q.2).map Sum.inr).map unmarkedTag=_
    rw [Measure.map_map measurable_unmarkedTag measurable_inr]
    have he := congrArg (fun μ : Measure FiniteTree => μ.map (Sum.inr : FiniteTree → Unit ⊕ FiniteTree))
      (actual_attachUniformTip_forget q.2)
    rw [Measure.map_map measurable_inr measurable_forgetTip,
      Measure.map_dirac' measurable_inr] at he
    exact he

theorem actual_recordedTipKernel_fibre (q : JointCemetery) :
    ∀ᵐ m ∂recordedTipKernel q, unmarkedTag m=selectedChildTag q := by
  have h : ∀ᵐ t ∂(recordedTipKernel q).map unmarkedTag, t=selectedChildTag q := by
    rw [actual_recordedTipKernel_unmark]
    exact ae_eq_dirac id
  exact ae_of_ae_map measurable_unmarkedTag.aemeasurable h

end WP.V5.Brownian.BC.SelectedChildTipExtension
