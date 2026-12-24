import Papers.WP.Proof.RandomGeometry.V5BCNative.ResidualChildPrefixKernel.Forget
import Papers.WP.Proof.RandomGeometry.V5BCNative.RawRootDecorationTV.ShiftedPrefix

/-! A true cemetery branch at nonpositive residual size. The infinite
coordinate still has the SAME full Source law; no fictitious size-zero
finite tree or favorable zero-cost probability is inserted. -/
noncomputable section
namespace WP.V5.Brownian.BC.ResidualChildPrefixKernel
open Common Common.Followup VertexRoot StarFactor WholePrefixCoupling
open MeasurePrefixTV RawRootDecorationTV MeasureTheory ProbabilityTheory Set

abbrev MarkedCemetery := Unit ⊕ MarkedFiniteTree

def taggedPrefix (h : ℕ) : MarkedCemetery → FullPrefixCarrier h :=
  Sum.elim (fun _ => Sum.inl ()) (actualPrefixCode h)

def taggedMismatch (θ : SpineType) (h : ℕ) : Set (MarkedCemetery × Spine θ.val) :=
  {p | taggedPrefix h p.1 ≠ sourcePrefix θ h p.2}

theorem measurable_taggedPrefix (h : ℕ) : Measurable (taggedPrefix h) :=
  measurable_const.sumElim (measurable_actualPrefixCode h)

theorem measurableSet_taggedMismatch (θ : SpineType) (h : ℕ) :
    MeasurableSet (taggedMismatch θ h) :=
  (measurableSet_eq_fun ((measurable_taggedPrefix h).comp measurable_fst)
    ((measurable_sourcePrefix θ h).comp measurable_snd)).compl

/-- A genuine Markov kernel on ALL complete decorations. Invalid remaining
size is recorded as actual failure, with cost one and unchanged Source. -/
theorem exists_actual_cemetery_residual_kernel (S : ClassicalSpineSource halfType) (n h : ℕ) :
    ∃ K : Kernel CompleteDecoration (MarkedCemetery × Spine halfType.val),
      IsMarkovKernel K ∧ ∀ d : CompleteDecoration,
        (K d).map Prod.snd=S.probability ∧
        (K d).map Prod.fst=(if n≤completeSideMass d then Measure.dirac (Sum.inl ())
          else (fixedSizeMarkedTreeMeasure halfType.val (n-completeSideMass d)).map Sum.inr) ∧
        (K d).real (taggedMismatch halfType h)=
          residualPrefixCost halfType (fun _ => h) n (completeSideMass d) := by
  obtain ⟨L,_,hL⟩ := exists_actual_whole_prefix_size_kernel halfType S h
  let tag : MarkedFiniteTree × Spine halfType.val → MarkedCemetery × Spine halfType.val :=
    fun p => (Sum.inr p.1,p.2)
  have htag : Measurable tag := (measurable_inr.comp measurable_fst).prodMk measurable_snd
  let bad : Measure (MarkedCemetery × Spine halfType.val) :=
    S.probability.map (fun w => (Sum.inl (),w))
  have hbad : Measurable (fun w : Spine halfType.val => ((Sum.inl () : MarkedCemetery),w)) :=
    measurable_const.prodMk measurable_id
  let F : ℕ → Measure (MarkedCemetery × Spine halfType.val) := fun m =>
    if 0 < m then (L m).map tag else bad
  have hp (m : ℕ) : IsProbabilityMeasure (F m) := by
    dsimp only [F]
    split_ifs with hm
    · let := (hL m hm).1
      exact (Measure.isProbabilityMeasure_map_iff htag.aemeasurable).mpr inferInstance
    · let := S.isProbability
      exact (Measure.isProbabilityMeasure_map_iff hbad.aemeasurable).mpr inferInstance
  let B : Kernel ℕ (MarkedCemetery × Spine halfType.val) :=
    {toFun := F,measurable' := measurable_of_countable _}
  have hsize : Measurable (fun d : CompleteDecoration => n-completeSideMass d) :=
    measurable_const.sub measurable_completeSideMass
  let K := B.comap (fun d : CompleteDecoration => n-completeSideMass d) hsize
  have hk : IsMarkovKernel K := ⟨fun d => hp _⟩
  refine ⟨K,hk,?_⟩
  intro d
  change (F (n-completeSideMass d)).map Prod.snd=_ ∧
    (F (n-completeSideMass d)).map Prod.fst=_ ∧
    (F (n-completeSideMass d)).real (taggedMismatch halfType h)=_
  by_cases hn : n≤completeSideMass d
  · have hm : ¬0 < n-completeSideMass d := by omega
    dsimp only [F]
    rw [ite_eq_right hm,ite_eq_left hn,residualPrefixCost,ite_eq_left hn]
    refine ⟨?_,?_,?_⟩
    · dsimp only [bad]
      rw [Measure.map_map measurable_snd hbad]
      exact Measure.map_id
    · dsimp only [bad]
      rw [Measure.map_map measurable_fst hbad]
      let := S.isProbability
      change S.probability.map (fun _ => (Sum.inl () : MarkedCemetery))=_
      simp
    · let := S.isProbability
      dsimp only [bad]
      rw [measureReal_def,Measure.map_apply hbad (measurableSet_taggedMismatch halfType h)]
      have he : (fun w : Spine halfType.val => ((Sum.inl () : MarkedCemetery),w)) ⁻¹'
          taggedMismatch halfType h=univ := by
        ext w
        simp [taggedMismatch,taggedPrefix,sourcePrefix]
      rw [he,measure_univ]
      norm_num
  · have hm : 0 < n-completeSideMass d := by omega
    obtain ⟨hmprob,hmfirst,hmsecond,hmerror⟩ := hL _ hm
    dsimp only [F]
    rw [ite_eq_left hm,ite_eq_right hn,residualPrefixCost,ite_eq_right hn,
      nativeEventTV,ite_eq_left hm]
    refine ⟨?_,?_,?_⟩
    · rw [Measure.map_map measurable_snd htag]
      exact hmsecond
    · rw [Measure.map_map measurable_fst htag,←hmfirst,
        Measure.map_map measurable_inr measurable_fst]
      rfl
    · rw [measureReal_def,Measure.map_apply htag (measurableSet_taggedMismatch halfType h)]
      exact hmerror

end WP.V5.Brownian.BC.ResidualChildPrefixKernel
