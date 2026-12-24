import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.PhysicalOutput
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixDelta.WholeDelta

/-! Actual root/full-prefix couplings with the proved physical measured-ball
comparison, for the SAME retained original forest. This is an established
output proposition, never a Source field or a wanted-law hypothesis. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGeometry
open MeasureTheory ProbabilityTheory Set Filter Common VertexRoot StarFactor
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint
open SelectedChildTipExtension ResidualChildPrefixKernel WholePrefixCoupling
open RawRootDecorationTV RootPrefixGluing RootPrefixDelta GrowingPrefixTV DecorationPath
open WP.V5.Brownian.BC.Geometry
open scoped Topology

def SampleBallComparison (n h : ℕ) (p : CodeJoined) : Prop :=
  ∀ (C : CompleteDecoration) (_hC : p.2.1=Sum.inr C)
    (_hgood : p∉originalMismatch n h)
    (k : ℕ) (_hk : k<h) (r : ℝ) (hr : 0<r)
    (_hNeg : trajectoryLabel p.2.2.val k <
      -6*r-2*cutLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩)
    (GF : GraftMetricRegularity (finiteGraftedData p.1.1.2))
    (GI : GraftMetricRegularity (infiniteGraftedData (attachSource C p.2.2))),
    ∃ e : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) ≃ᵢ
        ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r),
      e ⟨graftedAreaRoot (finiteGraftedData p.1.1.2) GF,by simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩=
        ⟨graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI,by
          simpa only [Metric.mem_closedBall,dist_self] using hr.le⟩ ∧
      MeasurePreserving e ((graftedArea (finiteGraftedData p.1.1.2) GF).comap
        (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (finiteGraftedData p.1.1.2) GF) r) →
          GraftedSurface (finiteGraftedData p.1.1.2) GF))
        ((graftedArea (infiniteGraftedData (attachSource C p.2.2)) GI).comap
          (Subtype.val : ↥(Metric.closedBall (graftedAreaRoot (infiniteGraftedData (attachSource C p.2.2)) GI) r) →
            GraftedSurface (infiniteGraftedData (attachSource C p.2.2)) GI))

lemma actual_sampleBallComparison (F : ClassicalFiniteGeometrySource)
    (n h : ℕ) (p : CodeJoined) (hs : forestLeafCount p.1.1.2=n)
    (hchild : unmarkedTag p.1.2=selectedChildTag (jointCode n p.1.1.2))
    (hsupp : ForestCellSupport p.1.1.2) : SampleBallComparison n h p := by
  intro C hC hgood k hk r hr hNeg GF GI
  exact actual_good_prefix_negative_label_measured_balls
    F n h p C hC hs hchild hgood hsupp k hk r hr hNeg GF GI

/-- Uniform prefix-error constant before the finite-geometry source,
the genuine full-spine source and delta. k+1 is native NONROOT N;
the original forest has total n=k+2=N+1 red leaves. -/
theorem actual_original_code_delta_physical_couplings :
    ∃ C : ℝ,0<C ∧ ∀ (_F : ClassicalFiniteGeometrySource) (S : ClassicalSpineSource halfType),
      ∀ δ : ℝ,0<δ → δ≤1 → ∃ Q : ℕ → Measure CodeJoined,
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
        Filter.limsup (fun k =>
          (Q k).real (originalMismatch (k+2) (floorSqrtDepth δ (k+2)))) atTop≤C*δ := by
  obtain ⟨C,hC,hcouple⟩ := actual_original_code_delta_prefix_couplings
  refine ⟨C,hC,?_⟩
  intro F S δ hδ hδ1
  obtain ⟨Q,hQ,herr⟩ := hcouple S δ hδ hδ1
  refine ⟨Q,?_,herr⟩
  intro k
  obtain ⟨hp,hcode,hforest,hsource,hrep,hchild,hbad⟩ := hQ k
  have hs : ∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2 := by
    have ha : ∀ᵐ z ∂(Q k).map (fun p => dropCode p.1),
        ForestCellSupport z.1 ∧ forestLeafCount z.1=k+2 := by
      rw [hforest]
      exact actual_tipForestLaw_ae_support_size (k+2)
    exact ae_of_ae_map (measurable_dropCode.comp measurable_fst).aemeasurable ha
  refine ⟨hp,hcode,hforest,hsource,hrep,hchild,hbad,hs,?_⟩
  filter_upwards [hs,hchild] with p hp hc
  exact actual_sampleBallComparison F (k+2) (floorSqrtDepth δ (k+2)) p hp.2 hc hp.1

end WP.V5.Brownian.BC.RootPrefixGeometry
