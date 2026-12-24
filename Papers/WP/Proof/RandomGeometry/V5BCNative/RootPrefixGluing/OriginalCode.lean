import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGluing.WholeForest
import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.ActualFiniteRecipe

/-! Retain the SAME original finite marked Code, full forest and ACTUAL
child/tip, while coupling to the infinite complete-root/full-Source law. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGluing
open Common VertexRoot StarFactor FiniteUniformRootMark FiniteAnySidePriorProposal
open SelectedChildJoint SelectedChildTipExtension ResidualChildPrefixKernel AreaPointAugmentation
open WholePrefixCoupling RawRootDecorationTV MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

abbrev CodeForest := MarkedCode × FiniteForestSeed
abbrev CodeForestTip := CodeForest × MarkedCemetery
abbrev CodeJoined := CodeForestTip × InfiniteRootSource

def dropCode (p : CodeForestTip) : ForestTip := (p.1.2,p.2)

theorem measurable_dropCode : Measurable dropCode :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

def codeTipKernel (n : ℕ) : Kernel CodeForest CodeForestTip :=
  Kernel.id ×ₖ (forestTipKernel n).comap Prod.snd measurable_snd

instance codeTipKernel_markov (n : ℕ) : IsMarkovKernel (codeTipKernel n) := by
  unfold codeTipKernel
  infer_instance

def codeTipLaw (J : Measure CodeForest) (n : ℕ) : Measure CodeForestTip := codeTipKernel n ∘ₘ J

lemma codeTipLaw_first (J : Measure CodeForest) (n : ℕ) :
    (codeTipLaw J n).map Prod.fst=J := by
  rw [codeTipLaw,Measure.map_comp _ _ measurable_fst,←Kernel.fst_eq,codeTipKernel,
    Kernel.fst_prod,Measure.id_comp]

lemma codeTipLaw_drop (J : Measure CodeForest) (n : ℕ) :
    (codeTipLaw J n).map dropCode=retainedForestTipKernel n ∘ₘ (J.map Prod.snd) := by
  rw [codeTipLaw,Measure.map_comp _ _ measurable_dropCode,
    ←kernel_comap_comp_map _ _ Prod.snd measurable_snd]
  congr 1
  funext p
  ext A hA
  rw [Kernel.map_apply' _ measurable_dropCode _ hA,codeTipKernel,
    Kernel.id_prod_apply' _ p (measurable_dropCode hA),Kernel.comap_apply,Kernel.comap_apply,
    retainedForestTipKernel_eq_map,
    Measure.map_apply (f := Prod.mk p.2) (measurable_const.prodMk measurable_id) hA]
  rfl

def originalMismatch (n h : ℕ) : Set CodeJoined :=
  {p | (dropCode p.1,p.2) ∈ forestMismatch n h}

theorem measurableSet_originalMismatch (n h : ℕ) : MeasurableSet (originalMismatch n h) :=
  (measurableSet_forestMismatch n h).preimage
    ((measurable_dropCode.comp measurable_fst).prodMk measurable_snd)

/-- Whole original finite marked Code and its full graph/lambda/area-point
forest representation remain on the probability space. The ACTUAL selected
child/tip and the full independent-in-law infinite root/Source are retained. -/
theorem actual_original_code_root_prefix_coupling (S : ClassicalSpineSource halfType) (k h : ℕ) :
    ∃ Q : Measure CodeJoined, IsProbabilityMeasure Q ∧
      Q.map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
      Q.map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
      Q.map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
      (∀ᵐ p ∂Q, FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
      (∀ᵐ p ∂Q, unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
      Q.real (originalMismatch (k+2) h)≤completeEventTV k+residualPrefixError (fun _ => h) (k+2) := by
  obtain ⟨J,hJ,hJfirst,hJsecond,hJrep⟩ := actual_native_finite_anyside_marked_recipe (k+1) (by omega)
  let := hJ
  obtain ⟨B,hB,hBfirst,hBsecond,hBchild,hBerror⟩ := actual_whole_forest_root_prefix_coupling S k h
  let := hB
  let μ := codeTipLaw J (k+2)
  let ν : Measure InfiniteRootSource := (infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability
  let : IsProbabilityMeasure μ := by unfold μ codeTipLaw;infer_instance
  let : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure ((infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability)
    rw [←hBsecond]
    infer_instance
  let : Nonempty CodeForestTip := nonempty_of_isProbabilityMeasure μ
  let : Nonempty InfiniteRootSource := nonempty_of_isProbabilityMeasure ν
  have hdrop : μ.map dropCode=tipForestLaw (k+2) := by
    rw [codeTipLaw_drop,hJsecond]
    rfl
  have hf : B.map Prod.fst=μ.map dropCode := hBfirst.trans hdrop.symm
  have hs : B.map Prod.snd=ν.map id := by simpa only [Measure.map_id] using hBsecond
  obtain ⟨Q,hQ,hQfirst,hQsecond,hpair⟩ := exists_whole_lift μ ν dropCode measurable_dropCode
    id measurable_id B hf hs
  have hm : Measurable (fun p : CodeJoined => (dropCode p.1,p.2)) :=
    (measurable_dropCode.comp measurable_fst).prodMk measurable_snd
  have he : Q (originalMismatch (k+2) h)=B (forestMismatch (k+2) h) := by
    calc
      Q (originalMismatch (k+2) h)=(Q.map (fun p => (dropCode p.1,p.2)))
          (forestMismatch (k+2) h) := (Measure.map_apply hm (measurableSet_forestMismatch (k+2) h)).symm
      _ = _ := congrArg (fun m : Measure ForestJoined => m (forestMismatch (k+2) h)) hpair
  have hfull : Q.map (fun p => p.1.1)=J := by
    calc
      Q.map (fun p => p.1.1)=(Q.map Prod.fst).map Prod.fst :=
        (Measure.map_map (μ := Q) (f := Prod.fst) (g := Prod.fst) measurable_fst measurable_fst).symm
      _ = J := by
        rw [hQfirst]
        exact codeTipLaw_first J (k+2)
  have hforest : Q.map (fun p => dropCode p.1)=tipForestLaw (k+2) := by
    calc
      Q.map (fun p => dropCode p.1)=(Q.map Prod.fst).map dropCode :=
        (Measure.map_map (μ := Q) (f := Prod.fst) (g := dropCode)
          measurable_dropCode measurable_fst).symm
      _ = tipForestLaw (k+2) := by rw [hQfirst];exact hdrop
  refine ⟨Q,hQ,?_,hforest,hQsecond,?_,?_,?_⟩
  · calc
      Q.map (fun p => p.1.1.1)=(Q.map (fun p => p.1.1)).map Prod.fst :=
        (Measure.map_map (μ := Q) (f := fun p : CodeJoined => p.1.1) (g := Prod.fst)
          measurable_fst (measurable_fst.comp measurable_fst)).symm
      _ = _ := by rw [hfull,hJfirst]
  · have hsupp : ∀ᵐ z ∂Q.map (fun p : CodeJoined => p.1.1), FiniteMarkedForestRepresents z.1 z.2 := by
      rw [hfull]
      exact hJrep
    exact ae_of_ae_map (μ := Q) (f := fun p : CodeJoined => p.1.1)
      (measurable_fst.comp measurable_fst).aemeasurable hsupp
  · have hsupp : ∀ᵐ z ∂Q.map (fun p : CodeJoined => dropCode p.1),
        unmarkedTag z.2=selectedChildTag (jointCode (k+2) z.1) := by
      rw [hforest]
      exact actual_tipForestLaw_selected_child (k+2)
    exact ae_of_ae_map (μ := Q) (f := fun p : CodeJoined => dropCode p.1)
      (measurable_dropCode.comp measurable_fst).aemeasurable hsupp
  · rw [measureReal_def,he]
    exact hBerror

end WP.V5.Brownian.BC.RootPrefixGluing
