import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGluing.RealError

/-! Actual root-TV coupling plus actual conditional n-M prefix coupling.
Every marginal/error condition is discharged on the original native laws. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGluing
open Common VertexRoot StarFactor ChildLaw SelectedChildTipExtension ResidualChildPrefixKernel
open WholePrefixCoupling RawRootDecorationTV MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

lemma withRootCemetery_error (S : ClassicalSpineSource halfType)
    (L : Kernel CompleteDecoration (MarkedCemetery × Spine halfType.val))
    (n h : ℕ) (he : ∀ C : CompleteDecoration,
      (L C).real (taggedMismatch halfType h)=
        residualPrefixCost halfType (fun _ => h) n (completeSideMass C)) :
    ∀ q : CompleteWithCemetery,
      ((withRootCemetery S L) q).real (taggedMismatch halfType h)=rootCost n h q := by
  intro q
  cases q with
  | inr C => exact he C
  | inl _ =>
    let := S.isProbability
    have hm : Measurable (fun w : Spine halfType.val => ((Sum.inl () : MarkedCemetery),w)) :=
      measurable_const.prodMk measurable_id
    change (S.probability.map (fun w => ((Sum.inl () : MarkedCemetery),w))).real
      (taggedMismatch halfType h)=1
    rw [measureReal_def,Measure.map_apply hm (measurableSet_taggedMismatch halfType h)]
    have hx : (fun w : Spine halfType.val => ((Sum.inl () : MarkedCemetery),w)) ⁻¹'
        taggedMismatch halfType h=univ := by
      ext w
      simp [taggedMismatch,taggedPrefix,sourcePrefix]
    rw [hx,measure_univ]
    norm_num

/-- Original total n=k+2 and native global nonroot size N=k+1. Root and
conditional prefix errors are joined on one ACTUAL probability space. -/
theorem actual_small_root_prefix_coupling (S : ClassicalSpineSource halfType) (k h : ℕ) :
    ∃ Q : Measure SmallJoined, IsProbabilityMeasure Q ∧
      Q.map Prod.fst=(tipForestLaw (k+2)).map (fun p => (completeCode (k+2) p.1,p.2)) ∧
      Q.map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
      Q.real (combinedMismatch h)≤completeEventTV k+residualPrefixError (fun _ => h) (k+2) := by
  obtain ⟨L,hL,hprops⟩ := exists_actual_cemetery_residual_kernel S (k+2) h
  let := hL
  let G := withRootCemetery S L
  let : IsMarkovKernel G := inferInstance
  let : IsMarkovKernel (G.map Prod.fst) := Kernel.IsMarkovKernel.map G measurable_fst
  have hsource (q : CompleteWithCemetery) : (G q).map Prod.snd=S.probability := by
    cases q with
    | inr C => exact (hprops C).1
    | inl _ =>
      change (S.probability.map (fun w => ((Sum.inl () : MarkedCemetery),w))).map Prod.snd=_
      rw [Measure.map_map (f := fun w : Spine halfType.val => ((Sum.inl () : MarkedCemetery),w))
        measurable_snd (measurable_const.prodMk measurable_id)]
      exact Measure.map_id
  have hfirst : recordedRootTipLaw (k+2)=firstKernel G ∘ₘ finiteCompleteLaw (k+2) := by
    apply actual_root_tip_law_of_actual_first_kernel (k+2) (G.map Prod.fst)
    · rw [Kernel.map_apply _ measurable_fst]
      exact withRootCemetery_first_cemetery S L
    · intro C hp
      rw [Kernel.map_apply _ measurable_fst]
      change (L C).map Prod.fst=_
      rw [(hprops C).2.1,ite_eq_right (by omega)]
      rfl
  have herror := withRootCemetery_error S L (k+2) h (fun C => (hprops C).2.2)
  obtain ⟨Rs,hRs,_⟩ := actual_complete_decoration_couplings
  obtain ⟨hR,hRf,hRsnd,hRerr⟩ := hRs k
  let := hR
  refine ⟨joinedMeasure G (Rs k),inferInstance,?_,?_,?_⟩
  · rw [joinedMeasure_first,hRf,←hfirst,actual_tipForestLaw_root_image]
  · rw [joinedMeasure_second G S hsource,hRsnd]
  · have hb := actual_joined_error_bound G (k+2) h herror (Rs k) hRsnd
    rw [hRerr] at hb
    exact hb

end WP.V5.Brownian.BC.RootPrefixGluing
