import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGluing.SmallCoupling

/-! Lift the actually joined small root/marked-child coupling back to the
SAME whole finite forest and its actual child/tip. No conditional forest
independence or whole-law lifting conclusion is assumed as a field. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGluing
open Common VertexRoot StarFactor SelectedChildJoint SelectedChildTipExtension ResidualChildPrefixKernel
open WholePrefixCoupling RawRootDecorationTV MeasureTheory ProbabilityTheory Set

abbrev ForestTip := FiniteForestSeed × MarkedCemetery
abbrev ForestJoined := ForestTip × InfiniteRootSource

def finiteObservation (n : ℕ) (p : ForestTip) : SmallFinite := (completeCode n p.1,p.2)

theorem measurable_finiteObservation (n : ℕ) : Measurable (finiteObservation n) :=
  ((measurable_completeCode n).comp measurable_fst).prodMk measurable_snd

def forestMismatch (n h : ℕ) : Set ForestJoined :=
  {p | (finiteObservation n p.1,p.2) ∈ combinedMismatch h}

theorem measurableSet_forestMismatch (n h : ℕ) : MeasurableSet (forestMismatch n h) :=
  (measurableSet_combinedMismatch h).preimage
    (((measurable_finiteObservation n).comp measurable_fst).prodMk measurable_snd)

/-- The original WHOLE finite forest, the actually selected child/tip and
an independent-in-law infinite complete root/full Source are coupled with
the real combined root/prefix error bound. -/
theorem actual_whole_forest_root_prefix_coupling (S : ClassicalSpineSource halfType) (k h : ℕ) :
    ∃ Q : Measure ForestJoined, IsProbabilityMeasure Q ∧
      Q.map Prod.fst=tipForestLaw (k+2) ∧
      Q.map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
      (∀ᵐ p ∂Q, unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1)) ∧
      Q.real (forestMismatch (k+2) h)≤completeEventTV k+residualPrefixError (fun _ => h) (k+2) := by
  obtain ⟨B,hB,hBfirst,hBsecond,hBerror⟩ := actual_small_root_prefix_coupling S k h
  let := hB
  let μ := tipForestLaw (k+2)
  let ν : Measure InfiniteRootSource := (infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability
  let : IsProbabilityMeasure (μ.map (finiteObservation (k+2))) := by
    change IsProbabilityMeasure ((tipForestLaw (k+2)).map
      (fun p => (completeCode (k+2) p.1,p.2)))
    rw [←hBfirst]
    infer_instance
  let : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_of_map (measurable_finiteObservation (k+2)).aemeasurable
  let : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure ((infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability)
    rw [←hBsecond]
    infer_instance
  let : Nonempty ForestTip := nonempty_of_isProbabilityMeasure μ
  let : Nonempty InfiniteRootSource := nonempty_of_isProbabilityMeasure ν
  have hsec : B.map Prod.snd=ν.map id := by simpa only [Measure.map_id] using hBsecond
  obtain ⟨Q,hQ,hQfirst,hQsecond,hpair⟩ := exists_whole_lift μ ν
    (finiteObservation (k+2)) (measurable_finiteObservation (k+2)) id measurable_id B hBfirst hsec
  have hm : Measurable (fun p : ForestJoined => (finiteObservation (k+2) p.1,p.2)) :=
    ((measurable_finiteObservation (k+2)).comp measurable_fst).prodMk measurable_snd
  have he : Q (forestMismatch (k+2) h)=B (combinedMismatch h) := by
    calc
      Q (forestMismatch (k+2) h)=(Q.map (fun p =>
          (finiteObservation (k+2) p.1,p.2))) (combinedMismatch h) :=
        (Measure.map_apply hm (measurableSet_combinedMismatch h)).symm
      _ = _ := congrArg (fun m : Measure SmallJoined => m (combinedMismatch h)) hpair
  refine ⟨Q,hQ,hQfirst,hQsecond,?_,?_⟩
  · exact ae_of_ae_map measurable_fst.aemeasurable
      (by rw [hQfirst];exact actual_tipForestLaw_selected_child (k+2))
  · rw [measureReal_def,he]
    exact hBerror

end WP.V5.Brownian.BC.RootPrefixGluing
