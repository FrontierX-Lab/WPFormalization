import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.Sampled

/-! Actual SAME Code/root/full-Source couplings retain ambient distances,
original restricted area and smooth hyperbolic structures on the SAME
closed-ball isometry. The old measurable failure event and bound are unchanged.
No Borel realization choice or WP/Palm law is inferred. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.SmoothNativeBalls
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry GrowingPrefixTV
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint SelectedChildTipExtension
open ResidualChildPrefixKernel WholePrefixCoupling RawRootDecorationTV PhysicalLabelCutoff
open GraftRealizationProposal GraftQuotientBallTransfer PhysicalOpenMargin CoherentRootRealization
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry

/-- The original marked surfaces have the same smooth measured radius ball
when their shared prefix succeeds at the threshold of the actual Borel route. -/
theorem actual_same_decoration_success_smooth_at_route_length (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (δ α : ℝ) (n : ℕ) (hn : 0 < n) (hα : 0 < α)
    (hdepth : cutoffDepth δ n < floorSqrtDepth δ n) (p : CodeJoined)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (hrep : FiniteMarkedForestRepresents p.1.1.1 p.1.1.2)
    (hsize : forestLeafCount p.1.1.2 = n)
    (hchild : unmarkedTag p.1.2 = selectedChildTag (jointCode n p.1.1.2))
    (hsupp : ForestCellSupport p.1.1.2)
    (hR : RootRealized p.2) (hp : p ∉ couplingFailureAtRouteLength δ α n) :
    SmoothPhysicalSuccess C F
      ⟨α * Real.sqrt (Real.sqrt (n : ℝ)), mul_nonneg hα.le (Real.sqrt_nonneg _)⟩ p := by
  obtain ⟨d,hd,RI,hnc,ha,_⟩ := hR
  obtain ⟨s,hrs,hs,d',hd',hball⟩ :=
    actual_success_larger_ballMatch_at_route_length F δ α n hn hα hdepth p hsize hchild hsupp hp
  have he : d' = d := Sum.inr.inj (hd'.symm.trans hd)
  subst d'
  have hIso := actual_finite_infinite_quotientBall_rooted_measured C p.1.1.1 p.1.1.2 hq hrep
    (F.realize ⟨forgetMark p.1.1.1,hq⟩).geometry _ RI ⟨s,hs.le⟩ (by
      intro GF
      obtain ⟨e,he,hm⟩ := hball GF RI.regular.metric
      exact ⟨e,he,hm.map_eq⟩)
  apply actual_physical_success_smooth C F _ p
  exact ⟨hq,s,hrs,hs,d,hd,RI,hnc,ha,hIso⟩

theorem actual_alpha_two_thirds_smooth_physical_couplings :
    ∃ σ : ℝ,0<σ ∧ ∃ K : ℝ,0<K ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource) (S : ClassicalSpineSource halfType)
        (α : ℝ) (hα : 0<α),α≤1 → ∃ Q : ℕ → Measure CodeJoined,
        (∀ k,IsProbabilityMeasure (Q k) ∧
          (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
          (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
          (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
          (∀ᵐ p ∂Q k,FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
          (∀ᵐ p ∂Q k,unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth (twoThirds α) (k+2)))≤
            completeEventTV k+residualPrefixError (floorSqrtDepth (twoThirds α)) (k+2) ∧
          (∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2) ∧
          (∀ᵐ p ∂Q k,SampleBallComparison (k+2) (floorSqrtDepth (twoThirds α) (k+2)) p)) ∧
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
            (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
            ∀ Z : ΩB → Path,AEMeasurable Z νB →
              (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
              limsup (fun k : ℕ => (Q k).real (couplingFailure (twoThirds α) α (k+2))) atTop≤
                K*twoThirds α ∧
              ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉couplingFailure (twoThirds α) α (k+2) →
                SmoothPhysicalSuccess C F ⟨α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
                  mul_nonneg hα.le (Real.sqrt_nonneg _)⟩ p := by
  obtain ⟨σ,hσ,K,hK,hcouple⟩ := actual_alpha_two_thirds_realized_physical_couplings
  refine ⟨σ,hσ,K,hK,?_⟩
  intro C F S α hα hα1
  obtain ⟨Q,hQ,hs⟩ := hcouple C F S α hα hα1
  refine ⟨Q,hQ,?_⟩
  intro ΩB _ νB _ B hB Z hZ hr
  obtain ⟨hf,hg⟩ := hs ΩB νB B hB Z hZ hr
  refine ⟨hf,?_⟩
  filter_upwards [hg] with k hk
  filter_upwards [hk] with p hp hgood
  exact actual_physical_success_smooth C F _ p (hp hgood)

/-- The same original Code coupling attains the paper's rate with the
failure event and smooth success both read at its actual Borel path length. -/
theorem actual_alpha_two_thirds_smooth_physical_couplings_at_route_length :
    ∃ σ : ℝ,0<σ ∧ ∃ K : ℝ,0<K ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource) (S : ClassicalSpineSource halfType)
        (α : ℝ) (hα : 0<α),α≤1 → ∃ Q : ℕ → Measure CodeJoined,
        (∀ k,IsProbabilityMeasure (Q k) ∧
          (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
          (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
          (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
          (∀ᵐ p ∂Q k,FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
          (∀ᵐ p ∂Q k,unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth (twoThirds α) (k+2)))≤
            completeEventTV k+residualPrefixError (floorSqrtDepth (twoThirds α)) (k+2) ∧
          (∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2) ∧
          (∀ᵐ p ∂Q k,SampleBallComparison (k+2) (floorSqrtDepth (twoThirds α) (k+2)) p)) ∧
        ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
            (B : ℝ≥0 → ΩB → ℝ),IsBrownianReal B νB →
            ∀ Z : ΩB → Path,AEMeasurable Z νB →
              (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
              limsup (fun k : ℕ => (Q k).real (couplingFailureAtRouteLength (twoThirds α) α (k+2))) atTop≤
                K*twoThirds α ∧
              ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉couplingFailureAtRouteLength (twoThirds α) α (k+2) →
                SmoothPhysicalSuccess C F ⟨α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),
                  mul_nonneg hα.le (Real.sqrt_nonneg _)⟩ p := by
  obtain ⟨σ,hσ,K,hK,hcouple⟩ := actual_coherent_alpha_two_thirds_couplings
  refine ⟨σ,hσ,K,hK,?_⟩
  intro C F S α hα hα1
  obtain ⟨Q,hQ,hs⟩ := hcouple F S α hα hα1
  refine ⟨Q,hQ,?_⟩
  intro ΩB _ νB _ B hB Z hZ hr
  obtain ⟨hRate,_,hR⟩ := hs ΩB νB B hB Z hZ hr
  have hLe (k : ℕ) : (Q k).real (couplingFailureAtRouteLength (twoThirds α) α (k+2)) ≤
      (Q k).real (couplingFailure (twoThirds α) α (k+2)) := by
    obtain ⟨hProb,_,_,_,_,hChild,_,hSupp,_⟩ := hQ k
    let := hProb
    have hSubset : ∀ᵐ p ∂Q k, p ∈ couplingFailureAtRouteLength (twoThirds α) α (k+2) →
        p ∈ couplingFailure (twoThirds α) α (k+2) := by
      filter_upwards [hSupp,hChild] with p hS hC hp
      exact actual_route_length_failure_implies_envelope_failure _ _ _ p hS.2 hC hS.1 hp
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSubset)
  refine ⟨(Filter.limsup_le_limsup (.of_forall hLe)
    (Filter.isCoboundedUnder_le_of_le atTop (fun _ => measureReal_nonneg))
    (isBoundedUnder_of_eventually_le (.of_forall fun k => by
      let := (hQ k).1
      exact measureReal_le_one))).trans hRate,?_⟩
  have hDepth := (tendsto_add_atTop_nat 2).eventually
    (cutoffDepth_strictly_inside (twoThirds α) (twoThirds_pos α hα))
  filter_upwards [hDepth] with k hk
  obtain ⟨_,hCode,_,_,hRep,hChild,_,hSupp,_⟩ := hQ k
  have hStrict := actual_joined_code_ae_strict (Q k) (k+1) (by omega) hCode
  filter_upwards [hStrict,hRep,hChild,hSupp,hR k] with p hq hrep hchild hsupp hreal hgood
  exact actual_same_decoration_success_smooth_at_route_length C F (twoThirds α) α (k+2)
    (by omega) hα hk p hq hrep hsupp.2 hchild hsupp.1 hreal hgood

end WP.V5.Brownian.BC.SmoothNativeBalls
