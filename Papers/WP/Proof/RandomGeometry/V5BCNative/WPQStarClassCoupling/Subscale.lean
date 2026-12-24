import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.Marginals
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.SourceScale
import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothSubscale.Actual

/-! Same original-WP / original-q-star class coupling with the actual
ambient measured smooth ball witness. Normal D/F/R are explicit; no new
law/limit field and no independent identification of two sigma witnesses. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff GrowingPrefixTV
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint SelectedChildTipExtension
open ResidualChildPrefixKernel WholePrefixCoupling RawRootDecorationTV SmoothNativeBalls SmoothSubscale
open FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw QInfiniteRealization InfiniteGraftBorel
open GraftRealizationProposal CoherentRootRealization
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External.HyperbolicPacking
open WP.V5.Local.AreaRootedClasses

def ActualClassSmoothSuccess (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (r : ℝ≥0) (p : CodeJoined) : Prop :=
  ∃ hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2,
    let RF := (F.realize ⟨forgetMark p.1.1.1,hq⟩).geometry
    ∃ d : CompleteDecoration,p.2.1=Sum.inr d ∧
      ∃ RI : GraftDevelopingRealization (infiniteGraftedData (attachSource d p.2.2)),
        ¬IsCofinite (actualGraftGroup RI.atlas RI.holonomy) ∧
        area (actualGraftGroup RI.atlas RI.holonomy) univ=∞ ∧
        jointClassKernel C F R p=Measure.dirac
          (finiteMarkedClass C F ⟨p.1.1.1,hq⟩,nativeClass C (attachSource d p.2.2) RI) ∧
        NativeSmoothBallRelation C (actualGroup RF.atlas RF.holonomy)
          (actualGraftGroup RI.atlas RI.holonomy)
          (projection (actualGroup RF.atlas RF.holonomy)
            (RF.atlas.chart (finiteMarkedVertex p.1.1.1) • p.1.1.1.2.2.2.2.val))
          (projection (actualGraftGroup RI.atlas RI.holonomy)
            (infiniteGraftedData (attachSource d p.2.2)).mark.2.2.val) r

theorem actual_class_success_of_smooth (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) (r : ℝ≥0)
    (p : CodeJoined)
    (hsupp : ∃ d : CompleteDecoration,p.2.1=Sum.inr d ∧ SeedSupport (attachSource d p.2.2))
    (h : SmoothPhysicalSuccess C F r p) : ActualClassSmoothSuccess C F R r p := by
  obtain ⟨hq,d,hd,RI,hnc,ha,hrel⟩ := h
  obtain ⟨e,he,hs⟩ := hsupp
  have heq : e=d := Sum.inr.inj (he.symm.trans hd)
  subst e
  refine ⟨hq,d,hd,RI,hnc,ha,?_,hrel⟩
  rcases p with ⟨a,t,w⟩
  change t=Sum.inr d at hd
  subst t
  rw [jointClassKernel_live C F R a d w hq hs,supportedGraftClass_eq_native C R _ RI]

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H}
  {hcomplete : CompleteAmbient M}

/-- Original full WP-area marginals and the original infinite q-star class
law, with one genuine raw coupling and SAME actual smooth measured balls.
The finite BC3 normal source dictionary stays explicitly conditional. -/
theorem actual_wp_q_star_subscale_couplings :
    ∃ σ : ℝ,0<σ ∧ ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
      (R : SupportedRealizations) (B : SourceBundle M hcomplete)
      (hs : ∀ k : ℕ,WP.Stable 0 ((k+1)+2))
      (W : ∀ k : ℕ,ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
      (_D : ∀ k : ℕ,ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
      (S : ClassicalSpineSource halfType) (r : ℕ → ℝ≥0),
      Tendsto (fun k : ℕ => (r k : ℝ)/Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) atTop (𝓝 0) →
      ∀ (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ),IsBrownianReal BB νB →
        ∀ Z : ΩB → Path,AEMeasurable Z νB →
          (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
          ∃ (Q : ℕ → Measure CodeJoined) (A : ℕ → Set CodeJoined) (h : ℕ → ℕ),
            (∀ k, (IsProbabilityMeasure (Q k) ∧
              (Q k).map (fun p => p.1.1.1)=markedCodeLaw 0 (k+1) ∧
              (Q k).map (fun p => dropCode p.1)=tipForestLaw (k+2) ∧
              (Q k).map Prod.snd=(infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability ∧
              (∀ᵐ p ∂Q k,FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) ∧
              (∀ᵐ p ∂Q k,unmarkedTag p.1.2=selectedChildTag (jointCode (k+2) p.1.1.2)) ∧
              (Q k).real (originalMismatch (k+2) (h k))≤completeEventTV k+
                residualPrefixError (fun _ => h k) (k+2) ∧
              (∀ᵐ p ∂Q k,ForestCellSupport p.1.1.2 ∧ forestLeafCount p.1.1.2=k+2) ∧
              (∀ᵐ p ∂Q k,SampleBallComparison (k+2) (h k) p)) ∧
              IsProbabilityMeasure (classCoupling C F R (Q k)) ∧
              (classCoupling C F R (Q k)).map Prod.fst=wpGHPLaw C B 0 ((k+1)+2) (hs k) ∧
              (classCoupling C F R (Q k)).map Prod.snd=infiniteClassLaw R S) ∧
            (∀ k,MeasurableSet (A k)) ∧
            Tendsto (fun k => (Q k).real (A k)) atTop (𝓝 0) ∧
            ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉A k → ActualClassSmoothSuccess C F R (r k) p := by
  obtain ⟨σ,hσ,hcouple⟩ := actual_subscale_smooth_physical_ball_couplings
  refine ⟨σ,hσ,?_⟩
  intro C F R B hs W D S r hscale ΩB _ νB _ BB hB Z hZ hr
  have hescape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hB Z hZ hr
  obtain ⟨Q,A,h,hQ,hA,hzero,hgood⟩ := hcouple C F S r hscale ΩB νB BB hB Z hZ hr
  refine ⟨Q,A,h,?_,hA,hzero,?_⟩
  · intro k
    let := (hQ k).1
    refine ⟨hQ k,?_⟩
    exact actual_classCoupling_wp_marginals C (by omega) (D k) R (Q k) S hescape
      (hQ k).2.1 (hQ k).2.2.2.1
  · filter_upwards [hgood] with k hk
    have ha := raw_joined_support_ae (Q k) (k+1) (by omega) S hescape
      (hQ k).2.1 (hQ k).2.2.2.1
    filter_upwards [hk,ha] with p hp hsupp hnot
    exact actual_class_success_of_smooth C F R (r k) p hsupp.2 (hp hnot)

/-- The original quantitative alpha^(2/3) bound, with one constant before
all sources and alpha, on the SAME genuine original-WP / q-star class pair. -/
theorem actual_wp_q_star_fixed_alpha_couplings :
    ∃ σ : ℝ,0<σ ∧ ∃ K : ℝ,0<K ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle M hcomplete)
        (hs : ∀ k : ℕ,WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ,ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ,ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType) (α : ℝ) (hα : 0<α),α≤1 →
        ∃ Q : ℕ → Measure CodeJoined,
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
            (BB : ℝ≥0 → ΩB → ℝ),IsBrownianReal BB νB →
            ∀ Z : ΩB → Path,AEMeasurable Z νB →
              (∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*BB ⟨t.val,t.property.1⟩ ω) →
              (∀ k,IsProbabilityMeasure (classCoupling C F R (Q k)) ∧
                (classCoupling C F R (Q k)).map Prod.fst=wpGHPLaw C B 0 ((k+1)+2) (hs k) ∧
                (classCoupling C F R (Q k)).map Prod.snd=infiniteClassLaw R S) ∧
              limsup (fun k : ℕ => (Q k).real (couplingFailure (twoThirds α) α (k+2))) atTop≤
                K*twoThirds α ∧
              ∀ᶠ k : ℕ in atTop,∀ᵐ p ∂Q k,p∉couplingFailure (twoThirds α) α (k+2) →
                ActualClassSmoothSuccess C F R
                  ⟨α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ)),mul_nonneg hα.le (Real.sqrt_nonneg _)⟩ p := by
  obtain ⟨σ,hσ,K,hK,hcouple⟩ := actual_alpha_two_thirds_smooth_physical_couplings
  refine ⟨σ,hσ,K,hK,?_⟩
  intro C F R B hs W D S α hα hα1
  obtain ⟨Q,hQ,hgood⟩ := hcouple C F S α hα hα1
  refine ⟨Q,hQ,?_⟩
  intro ΩB _ νB _ BB hB Z hZ hr
  have hescape := actual_source_escape_of_any_positive_scale σ hσ halfType S ΩB νB BB hB Z hZ hr
  obtain ⟨hbound,hgeom⟩ := hgood ΩB νB BB hB Z hZ hr
  refine ⟨?_,hbound,?_⟩
  · intro k
    let := (hQ k).1
    exact actual_classCoupling_wp_marginals C (by omega) (D k) R (Q k) S hescape
      (hQ k).2.1 (hQ k).2.2.2.1
  · filter_upwards [hgeom] with k hk
    have ha := raw_joined_support_ae (Q k) (k+1) (by omega) S hescape
      (hQ k).2.1 (hQ k).2.2.2.1
    filter_upwards [hk,ha] with p hp hsupp hnot
    exact actual_class_success_of_smooth C F R _ p hsupp.2 (hp hnot)

end WP.V5.Brownian.BC.WPQStarClassCoupling
