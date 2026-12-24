import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildTipExtension.RootDisintegration

/-! Instantiate the OWN finite marked-child disintegration with the genuine
whole-prefix coupling kernel, retaining the actual outer root cemetery.
No conditional-law premise or result-bearing Source field is left. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedChildTipExtension
open Common VertexRoot StarFactor SelectedChildJoint ResidualChildPrefixKernel
open WholePrefixCoupling RawRootDecorationTV MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

def withRootCemetery (S : ClassicalSpineSource halfType)
    (K : Kernel CompleteDecoration (MarkedCemetery × Spine halfType.val)) :
    Kernel CompleteWithCemetery (MarkedCemetery × Spine halfType.val) where
  toFun := Sum.elim (fun _ => S.probability.map (fun w => (Sum.inl (),w))) K
  measurable' := measurable_const.sumElim K.measurable

instance withRootCemetery_markov (S : ClassicalSpineSource halfType)
    (K : Kernel CompleteDecoration (MarkedCemetery × Spine halfType.val)) [IsMarkovKernel K] :
    IsMarkovKernel (withRootCemetery S K) := by
  constructor
  intro q
  cases q with
  | inl _ =>
    let := S.isProbability
    have hm : Measurable (fun w : Spine halfType.val => ((Sum.inl () : MarkedCemetery),w)) :=
      measurable_const.prodMk measurable_id
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  | inr C =>
    change IsProbabilityMeasure (K C)
    infer_instance

lemma withRootCemetery_first_cemetery (S : ClassicalSpineSource halfType)
    (K : Kernel CompleteDecoration (MarkedCemetery × Spine halfType.val)) :
    ((withRootCemetery S K) (Sum.inl ())).map Prod.fst=Measure.dirac (Sum.inl ()) := by
  let := S.isProbability
  change (S.probability.map (fun w => ((Sum.inl () : MarkedCemetery),w))).map Prod.fst=_
  rw [Measure.map_map (f := fun w : Spine halfType.val => ((Sum.inl () : MarkedCemetery),w))
    measurable_fst (measurable_const.prodMk measurable_id)]
  change S.probability.map (fun _ => (Sum.inl () : MarkedCemetery))=_
  simp

/-- An ACTUAL whole-prefix kernel whose first joint law is precisely the
same original finite forest with its actual selected child and auxiliary
uniform tip. All law/cemetery/source hypotheses are discharged. -/
theorem exists_actual_recorded_root_prefix_kernel (S : ClassicalSpineSource halfType) (n h : ℕ) :
    ∃ K : Kernel CompleteWithCemetery (MarkedCemetery × Spine halfType.val),
      IsMarkovKernel K ∧
      (∀ q : CompleteWithCemetery, (K q).map Prod.snd=S.probability) ∧
      (tipForestLaw n).map (fun p => (completeCode n p.1,p.2))=
        (Kernel.id ×ₖ K.map Prod.fst) ∘ₘ finiteCompleteLaw n ∧
      ∀ C : CompleteDecoration, (K (Sum.inr C)).real (taggedMismatch halfType h)=
        residualPrefixCost halfType (fun _ => h) n (completeSideMass C) := by
  obtain ⟨L,hL,hprops⟩ := exists_actual_cemetery_residual_kernel S n h
  let := hL
  let K := withRootCemetery S L
  have hK : IsMarkovKernel K := inferInstance
  let : IsMarkovKernel K := hK
  let : IsMarkovKernel (K.map Prod.fst) := Kernel.IsMarkovKernel.map K measurable_fst
  have hsecond (q : CompleteWithCemetery) : (K q).map Prod.snd=S.probability := by
    cases q with
    | inl _ =>
      change (S.probability.map (fun w => ((Sum.inl () : MarkedCemetery),w))).map Prod.snd=_
      rw [Measure.map_map (f := fun w : Spine halfType.val => ((Sum.inl () : MarkedCemetery),w))
        measurable_snd (measurable_const.prodMk measurable_id)]
      exact Measure.map_id
    | inr C => exact (hprops C).1
  have hfirst : recordedRootTipLaw n=(Kernel.id ×ₖ K.map Prod.fst) ∘ₘ finiteCompleteLaw n := by
    apply actual_root_tip_law_of_actual_first_kernel n (K.map Prod.fst)
    · rw [Kernel.map_apply _ measurable_fst]
      exact withRootCemetery_first_cemetery S L
    · intro C hp
      rw [Kernel.map_apply _ measurable_fst]
      change (L C).map Prod.fst=_
      rw [(hprops C).2.1,ite_eq_right (by omega)]
      rfl
  refine ⟨K,hK,hsecond,?_,fun C => (hprops C).2.2⟩
  rw [actual_tipForestLaw_root_image,hfirst]

end WP.V5.Brownian.BC.SelectedChildTipExtension
