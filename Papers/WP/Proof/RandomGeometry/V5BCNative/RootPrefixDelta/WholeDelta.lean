import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixDelta.MeanDelta

/-! Quantitative fixed-delta consumption of the SAME actual whole-Code/root/
remaining-child coupling. No physical WP ball or Brownian-plane conclusion
is asserted here. k+1 is global NONROOT N; original total n=k+2=N+1. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixDelta
open Common VertexRoot StarFactor FiniteUniformRootMark FiniteAnySidePriorProposal
open SelectedChildJoint SelectedChildTipExtension ResidualChildPrefixKernel
open WholePrefixCoupling RawRootDecorationTV RootPrefixGluing GrowingPrefixTV
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

theorem actual_original_code_delta_prefix_couplings :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ClassicalSpineSource halfType,
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ Q : ℕ → Measure CodeJoined,
        (∀ k, IsProbabilityMeasure (Q k) ∧
          (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
          (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
          (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
          (∀ᵐ p ∂Q k, FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
          (∀ᵐ p ∂Q k, unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))≤
            completeEventTV k+residualPrefixError (floorSqrtDepth δ) (k+2)) ∧
        Filter.limsup (fun k =>
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))) atTop ≤ C*δ := by
  obtain ⟨C,hC,hmean⟩ := actual_residual_delta_eventual_bound
  refine ⟨C,hC,?_⟩
  intro S δ hδ hδ1
  choose Q hQ hcode hforest hsource hrep hchild herr using
    (fun k => actual_original_code_root_prefix_coupling S k (floorSqrtDepth δ (k+2)))
  refine ⟨Q,(fun k => ⟨hQ k,hcode k,hforest k,hsource k,hrep k,hchild k,herr k⟩),?_⟩
  apply le_of_forall_pos_le_add
  intro τ hτ
  have hres := (tendsto_add_atTop_nat 2).eventually
    (hmean δ hδ hδ1 (τ/2) (by positivity))
  have hroot := (tendsto_order.mp actual_complete_decoration_tv_tendsto).2
    (τ/2) (by positivity)
  have hb : ∀ᶠ k : ℕ in atTop,
      (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))≤C*δ+τ := by
    filter_upwards [hres,hroot] with k hr ht
    have he := herr k
    change (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))≤
      completeEventTV k+residualPrefixError (floorSqrtDepth δ) (k+2) at he
    linarith
  exact Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop (fun _ => measureReal_nonneg)) hb

/-- The complete three-field Source is genuinely constructed by IT, with
all literal full-side-tree prefixes. No desired limiting law is a field. -/
theorem actual_genuine_source_original_code_delta_prefix_couplings :
    ∃ C : ℝ, 0 < C ∧ ∃ S : ClassicalSpineSource halfType,
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ Q : ℕ → Measure CodeJoined,
        (∀ k, IsProbabilityMeasure (Q k) ∧
          (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
          (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
          (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
          (∀ᵐ p ∂Q k, FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
          (∀ᵐ p ∂Q k, unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))≤
            completeEventTV k+residualPrefixError (floorSqrtDepth δ) (k+2)) ∧
        Filter.limsup (fun k =>
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))) atTop ≤ C*δ := by
  obtain ⟨C,hC,hcouple⟩ := actual_original_code_delta_prefix_couplings
  obtain ⟨S⟩ := classical_spine_source_exists halfType
  exact ⟨C,hC,S,hcouple S⟩

end WP.V5.Brownian.BC.RootPrefixDelta
