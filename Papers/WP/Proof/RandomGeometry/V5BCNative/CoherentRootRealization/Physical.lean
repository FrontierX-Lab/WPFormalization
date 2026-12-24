import Papers.WP.Proof.RandomGeometry.V5BCNative.CoherentRootRealization.Actual

/-! Actual same-sample physical finite/infinite realized balls with an open
margin and the genuine alpha^(2/3) error. No across-code Borel decoder or
smooth/WP law is asserted by the existential geometric output. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.CoherentRootRealization
open Common VertexRoot StarFactor RootPrefixGluing RootPrefixGeometry GrowingPrefixTV
open FiniteUniformRootMark FiniteAnySidePriorProposal SelectedChildJoint SelectedChildTipExtension
open ResidualChildPrefixKernel WholePrefixCoupling RawRootDecorationTV PhysicalLabelCutoff
open GraftRealizationProposal GraftQuotientBallTransfer PhysicalOpenMargin
open WP.Probability.SpineClassicalProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry

/-- Literal same-sample geometric existence, not a measurable choice or a
Source/result field. The larger closed balls carry ambient metrics and
original unnormalized hyperbolic areas, with their original area roots. -/
def PhysicalSuccess (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (r : ℝ) (p : CodeJoined) : Prop :=
  ∃ hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2,
    let RF := (F.realize ⟨forgetMark p.1.1.1,hq⟩).geometry
    ∃ s : ℝ, r < s ∧ ∃ (hs : 0 < s) (d : CompleteDecoration), p.2.1=Sum.inr d ∧
      ∃ RI : GraftDevelopingRealization (infiniteGraftedData (attachSource d p.2.2)),
        ¬IsCofinite (actualGraftGroup RI.atlas RI.holonomy) ∧
        area (actualGraftGroup RI.atlas RI.holonomy) univ=∞ ∧
        RootedMeasuredIsometry
          (closedBallSpace (quotientPointedAt C (actualGroup RF.atlas RF.holonomy)
            (projection (actualGroup RF.atlas RF.holonomy)
              (RF.atlas.chart (finiteMarkedVertex p.1.1.1) • p.1.1.1.2.2.2.2.val))).toPointedMeasured ⟨s,hs.le⟩)
          (closedBallSpace (quotientPointedAt C (actualGraftGroup RI.atlas RI.holonomy)
            (projection (actualGraftGroup RI.atlas RI.holonomy)
              (infiniteGraftedData (attachSource d p.2.2)).mark.2.2.val)).toPointedMeasured ⟨s,hs.le⟩)

lemma actual_success_realized_physical (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (δ α : ℝ) (n : ℕ) (hn : 0 < n) (hα : 0 < α)
    (hdepth : cutoffDepth δ n < floorSqrtDepth δ n) (p : CodeJoined)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (hrep : FiniteMarkedForestRepresents p.1.1.1 p.1.1.2)
    (hcomp : SampleBallComparison n (floorSqrtDepth δ n) p)
    (hR : RootRealized p.2) (hp : p ∉ couplingFailure δ α n) :
    PhysicalSuccess C F (α*Real.sqrt (Real.sqrt (n : ℝ))) p := by
  obtain ⟨d,hd,RI,hnc,ha,_hr⟩ := hR
  obtain ⟨s,hrs,hs,d',hd',hi⟩ := actual_source_success_larger_quotientBall_isometry
    C F δ α n hn hα hdepth p hq hrep hcomp hp
  have he : d'=d := Sum.inr.inj (hd'.symm.trans hd)
  subst d'
  exact ⟨hq,s,hrs,hs,d,hd,RI,hnc,ha,hi RI⟩


theorem actual_alpha_two_thirds_realized_physical_couplings :
    ∃ σ : ℝ,0<σ ∧ ∃ K : ℝ,0<K ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource) (S : ClassicalSpineSource halfType)
        (α : ℝ) (_hα : 0<α),α≤1 → ∃ Q : ℕ → Measure CodeJoined,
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
                PhysicalSuccess C F (α*Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))) p := by
  obtain ⟨σ,hσ,K,hK,hcouple⟩ := actual_coherent_alpha_two_thirds_couplings
  refine ⟨σ,hσ,K,hK,?_⟩
  intro C F S α hα hα1
  obtain ⟨Q,hQ,hs⟩ := hcouple F S α hα hα1
  refine ⟨Q,hQ,?_⟩
  intro ΩB _ νB _ B hB Z hZ hr
  obtain ⟨hf,_hball,hR⟩ := hs ΩB νB B hB Z hZ hr
  refine ⟨hf,?_⟩
  have hd := (tendsto_add_atTop_nat 2).eventually
    (cutoffDepth_strictly_inside (twoThirds α) (twoThirds_pos α hα))
  filter_upwards [hd] with k hk
  have hstrict := actual_joined_code_ae_strict (Q k) (k+1) (by omega) (hQ k).2.1
  have hrep := (hQ k).2.2.2.2.1
  have hcomp := (hQ k).2.2.2.2.2.2.2.2
  filter_upwards [hstrict,hrep,hcomp,hR k] with p hp hrep hcomp hR hgood
  exact actual_success_realized_physical C F (twoThirds α) α (k+2) (by omega)
    hα hk p hp hrep hcomp hR hgood

end WP.V5.Brownian.BC.CoherentRootRealization
