import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGluing.OriginalCode

/-! Actual whole original-Code/root/remaining-child growing-prefix coupling.
The root-TV error and true residual conditional-prefix error are BOTH proved
to vanish; no desired joint law, independence or limit is a premise. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGluing
open Common VertexRoot StarFactor FiniteUniformRootMark FiniteAnySidePriorProposal
open SelectedChildJoint SelectedChildTipExtension ResidualChildPrefixKernel
open WholePrefixCoupling RawRootDecorationTV MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

theorem actual_original_code_growing_prefix_couplings (S : ClassicalSpineSource halfType)
    (h : ℕ → ℕ) (hh : Tendsto (fun n => (h n : ℝ)/Real.sqrt (n : ℝ)) atTop (𝓝 (0 : ℝ))) :
    ∃ Q : ℕ → Measure CodeJoined,
      (∀ k, IsProbabilityMeasure (Q k) ∧
        (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
        (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
        (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
        (∀ᵐ p ∂Q k, FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
        (∀ᵐ p ∂Q k, unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
        (Q k).real (originalMismatch (k+2) (h (k+2)))≤
          completeEventTV k+residualPrefixError h (k+2)) ∧
      Tendsto (fun k => (Q k).real (originalMismatch (k+2) (h (k+2)))) atTop (𝓝 (0 : ℝ)) := by
  choose Q hQ hcode hforest hsource hrep hchild herr using
    (fun k => actual_original_code_root_prefix_coupling S k (h (k+2)))
  refine ⟨Q,(fun k => ⟨hQ k,hcode k,hforest k,hsource k,hrep k,hchild k,herr k⟩),?_⟩
  have hres := (actual_residual_prefix_error_tendsto h hh).comp (tendsto_add_atTop_nat 2)
  have hu : Tendsto (fun k => completeEventTV k+residualPrefixError h (k+2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add,Function.comp_def] using actual_complete_decoration_tv_tendsto.add hres
  exact squeeze_zero (fun _ => measureReal_nonneg) herr hu

/-- The Source is itself the genuine original3-field IT object. This
existence does not inherit the old rejected BC source-existence sorry. -/
theorem actual_genuine_source_original_code_growing_prefix_couplings
    (h : ℕ → ℕ) (hh : Tendsto (fun n => (h n : ℝ)/Real.sqrt (n : ℝ)) atTop (𝓝 (0 : ℝ))) :
    ∃ S : ClassicalSpineSource halfType,
    ∃ Q : ℕ → Measure CodeJoined,
      (∀ k, IsProbabilityMeasure (Q k) ∧
        (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
        (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
        (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
        (∀ᵐ p ∂Q k, FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
        (∀ᵐ p ∂Q k, unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
        (Q k).real (originalMismatch (k+2) (h (k+2)))≤
          completeEventTV k+residualPrefixError h (k+2)) ∧
      Tendsto (fun k => (Q k).real (originalMismatch (k+2) (h (k+2)))) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨S⟩ := classical_spine_source_exists halfType
  exact ⟨S,actual_original_code_growing_prefix_couplings S h hh⟩

end WP.V5.Brownian.BC.RootPrefixGluing
