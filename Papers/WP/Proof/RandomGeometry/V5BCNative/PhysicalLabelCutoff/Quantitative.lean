import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalLabelCutoff.Events

/-! Actual joint original-Code/root/full-prefix couplings, with an explicit
measurable failure event and quantitative physical measured-ball success.
No desired probability or geometric law is an interface field. -/
noncomputable section
set_option maxHeartbeats 4000000
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.PhysicalLabelCutoff
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry RootPrefixDelta GrowingPrefixTV
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint SelectedChildTipExtension
open ResidualChildPrefixKernel WholePrefixCoupling RawRootDecorationTV
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry

theorem actual_quantitative_physical_ball_couplings :
    ∃ σ : ℝ,0<σ ∧ ∃ C : ℝ,0<C ∧
      ∀ (_F : ClassicalFiniteGeometrySource) (S : ClassicalSpineSource halfType)
        (δ : ℝ),0<δ → δ≤1 → ∃ Q : ℕ → Measure CodeJoined,
        (∀ k,IsProbabilityMeasure (Q k) ∧
          (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
          (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
          (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
          (∀ᵐ p ∂Q k,FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
          (∀ᵐ p ∂Q k,unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))≤
            completeEventTV k+residualPrefixError (floorSqrtDepth δ) (k+2) ∧
          (∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2) ∧
          (∀ᵐ p ∂Q k,SampleBallComparison (k+2) (floorSqrtDepth δ (k+2)) p)) ∧
        ∀ (α : ℝ) (hα : 0<α),
          ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
            (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
            ∀ Z : ΩB → Path,AEMeasurable Z νB →
              (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
              limsup (fun k : ℕ => (Q k).real (couplingFailure δ α (k+2))) atTop≤
                C*δ+Real.sqrt (2/Real.pi)*((6*α*(1/Real.sqrt (δ/2)))/σ) ∧
              ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉couplingFailure δ α (k+2) →
                BallMatch (α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)))
                  (mul_pos hα (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))) p := by
  obtain ⟨σ,hσ,hmin⟩ := actual_root_source_negative_cut_bound
  obtain ⟨C,hC,hcouple⟩ := actual_original_code_delta_physical_couplings
  refine ⟨σ,hσ,C,hC,?_⟩
  intro F S δ hδ hδ1
  obtain ⟨Q,hQ,hprefix⟩ := hcouple F S δ hδ hδ1
  refine ⟨Q,hQ,?_⟩
  intro α hα ΩB _ νB _ B hB Z hZ hr
  have hμ : IsProbabilityMeasure (rootSourceLaw S) := rootSourceLaw_probability S
  have hm := hmin S δ hδ α hα.le ΩB νB B hB Z hZ hr
  have hn (k : ℕ) : (Q k) (Prod.snd ⁻¹' noNegativeCut δ α (k+2))=
      rootSourceLaw S (noNegativeCut δ α (k+2)) := by
    have hs : (Q k).map (Prod.snd : CodeJoined → RootSourcePair)=rootSourceLaw S := (hQ k).2.2.2.1
    erw [←hs,Measure.map_apply measurable_snd (measurableSet_noNegativeCut δ α (k+2))]
    rfl
  have hc (k : ℕ) : (Q k) (Prod.snd ⁻¹' rootCemetery)=0 := by
    have hs : (Q k).map (Prod.snd : CodeJoined → RootSourcePair)=rootSourceLaw S := (hQ k).2.2.2.1
    erw [←Measure.map_apply measurable_snd measurableSet_rootCemetery,hs]
    exact rootSourceLaw_cemetery S
  have hshift : limsup (fun k : ℕ => rootSourceLaw S (noNegativeCut δ α (k+2))) atTop=
      limsup (fun n : ℕ => rootSourceLaw S (noNegativeCut δ α n)) atTop := by
    change limsup ((fun n => rootSourceLaw S (noNegativeCut δ α n)) ∘ fun k : ℕ => k+2) atTop=_
    rw [Filter.limsup_comp,Filter.map_add_atTop_eq_nat]
  have hnlim : limsup (fun k : ℕ => (Q k) (Prod.snd ⁻¹' noNegativeCut δ α (k+2))) atTop≤
      ENNReal.ofReal (Real.sqrt (2/Real.pi)*((6*α*(1/Real.sqrt (δ/2)))/σ)) := by
    simpa only [hn,hshift] using hm
  have hnreal : limsup (fun k : ℕ => (Q k).real (Prod.snd ⁻¹' noNegativeCut δ α (k+2))) atTop≤
      Real.sqrt (2/Real.pi)*((6*α*(1/Real.sqrt (δ/2)))/σ) := by
    have hfin : ∀ᶠ k : ℕ in atTop,(Q k) (Prod.snd ⁻¹' noNegativeCut δ α (k+2))≠∞ :=
      .of_forall fun k => by let := (hQ k).1;exact measure_ne_top _ _
    have hbd : IsBoundedUnder (·≤·) atTop (fun k : ℕ =>
        ((Q k) (Prod.snd ⁻¹' noNegativeCut δ α (k+2))).toReal) :=
      isBoundedUnder_of_eventually_le (.of_forall fun k => by let := (hQ k).1;exact measureReal_le_one)
    change limsup (fun k : ℕ => ((Q k) (Prod.snd ⁻¹' noNegativeCut δ α (k+2))).toReal) atTop≤_
    rw [←ENNReal.toReal_limsup hfin hbd]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnlim).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hbound (k : ℕ) : (Q k).real (couplingFailure δ α (k+2))≤
      (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))+
        (Q k).real (Prod.snd ⁻¹' noNegativeCut δ α (k+2)) := by
    let := (hQ k).1
    have he : (Q k).real (Prod.snd ⁻¹' rootCemetery)=0 := by rw [Measure.real,hc,ENNReal.toReal_zero]
    unfold couplingFailure
    have hu := measureReal_union_le (μ := Q k)
      (originalMismatch (k+2) (floorSqrtDepth δ (k+2)) ∪ Prod.snd ⁻¹' noNegativeCut δ α (k+2))
      (Prod.snd ⁻¹' rootCemetery)
    rw [he,add_zero] at hu
    exact hu.trans (measureReal_union_le _ _)
  constructor
  · have hmono := Filter.limsup_le_limsup (.of_forall hbound)
      (Filter.isCoboundedUnder_le_of_le atTop (fun _ => measureReal_nonneg))
      (isBoundedUnder_of_eventually_le (.of_forall fun k => by
        let := (hQ k).1
        exact add_le_add (measureReal_le_one (μ := Q k)) (measureReal_le_one (μ := Q k))))
    apply hmono.trans
    apply (limsup_add_le ?_ ?_ ?_ ?_).trans (add_le_add hprefix hnreal)
    · exact isBoundedUnder_of_eventually_ge (.of_forall fun _ => measureReal_nonneg)
    · exact isBoundedUnder_of_eventually_le (.of_forall fun k => by let := (hQ k).1;exact measureReal_le_one)
    · exact Filter.isCoboundedUnder_le_of_le atTop (fun _ => measureReal_nonneg)
    · exact isBoundedUnder_of_eventually_le (.of_forall fun k => by let := (hQ k).1;exact measureReal_le_one)
  · have hd := (tendsto_add_atTop_nat 2).eventually (cutoffDepth_strictly_inside δ hδ)
    filter_upwards [hd] with k hk
    obtain ⟨_,_,_,_,_,_,_,_,ha⟩ := hQ k
    filter_upwards [ha] with p hp hgood
    exact actual_success_ballMatch δ α (k+2) (by omega) hα hk p hp hgood

end WP.V5.Brownian.BC.PhysicalLabelCutoff
