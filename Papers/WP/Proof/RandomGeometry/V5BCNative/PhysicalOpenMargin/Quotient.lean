import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalOpenMargin.Events

/-! The strict larger-radius margin reaches the SAME original finite and
infinite physical orbit quotients, preserving their unnormalized areas. -/
noncomputable section
open scoped NNReal
namespace WP.V5.Brownian.BC.PhysicalOpenMargin
open MeasureTheory Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff GraftRealizationProposal
open GrowingPrefixTV GraftQuotientBallTransfer
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.ProperZero

theorem actual_finite_infinite_quotientBall_rooted_measured (C : QuotientClassicalGeometry)
    (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (RF : DevelopingRealization (.inl (forgetMark q)))
    (g : GraftedData) (RI : GraftDevelopingRealization g) (r : ℝ≥0)
    (hballs : ∀ GF : GraftMetricRegularity (finiteGraftedData d),
      RootedMeasuredIsometry (closedBallSpace (graftPointed (finiteGraftedData d) GF) r)
        (closedBallSpace (graftPointed g RI.regular.metric) r)) :
    RootedMeasuredIsometry
      (closedBallSpace (quotientPointedAt C (actualGroup RF.atlas RF.holonomy)
        (projection (actualGroup RF.atlas RF.holonomy)
          (RF.atlas.chart (finiteMarkedVertex q) • q.2.2.2.2.val))).toPointedMeasured r)
      (closedBallSpace (quotientPointedAt C (actualGraftGroup RI.atlas RI.holonomy)
        (projection (actualGraftGroup RI.atlas RI.holonomy) g.mark.2.2.val)).toPointedMeasured r) := by
  obtain ⟨GF,eF,hmF,hrF⟩ := FiniteForestGeometry.actual_finite_representation_isometry q d hq hrep RF.regular
  have hFG : RootedMeasuredIsometry (codeMarkedPointed q RF) (graftPointed (finiteGraftedData d) GF) :=
    ⟨eF,hrF,hmF.map_eq⟩
  have hF := actual_code_realization_rooted_measure_isometry C q RF
  have hI := actual_realization_rooted_measure_isometry C g RI
  have hFP := measured_closedBall (measured_trans (measured_symm hF) hFG) r
  have hIP := measured_closedBall hI r
  exact measured_trans hFP (measured_trans (hballs GF) hIP)

/-- The original successful sample gives a true measured isometry on a
strictly larger physical ball, not just an equality of abstract classes.
Every point of the requested closed ball therefore has a genuine ambient
open neighborhood within the same comparison domain. -/
theorem actual_source_success_larger_quotientBall_isometry (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (δ α : ℝ) (n : ℕ) (hn : 0 < n) (hα : 0 < α)
    (hdepth : cutoffDepth δ n < floorSqrtDepth δ n) (p : CodeJoined)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (hrep : FiniteMarkedForestRepresents p.1.1.1 p.1.1.2)
    (hcomp : SampleBallComparison n (floorSqrtDepth δ n) p)
    (hp : p ∉ couplingFailure δ α n) :
    let RF := (F.realize ⟨forgetMark p.1.1.1,hq⟩).geometry
    ∃ s : ℝ, α*Real.sqrt (Real.sqrt (n : ℝ)) < s ∧
      ∃ (hs : 0 < s) (d : CompleteDecoration), p.2.1=Sum.inr d ∧
        ∀ RI : GraftDevelopingRealization (infiniteGraftedData (attachSource d p.2.2)),
          RootedMeasuredIsometry
            (closedBallSpace (quotientPointedAt C (actualGroup RF.atlas RF.holonomy)
              (projection (actualGroup RF.atlas RF.holonomy)
                (RF.atlas.chart (finiteMarkedVertex p.1.1.1) • p.1.1.1.2.2.2.2.val))).toPointedMeasured ⟨s,hs.le⟩)
            (closedBallSpace (quotientPointedAt C (actualGraftGroup RI.atlas RI.holonomy)
              (projection (actualGraftGroup RI.atlas RI.holonomy)
                (infiniteGraftedData (attachSource d p.2.2)).mark.2.2.val)).toPointedMeasured ⟨s,hs.le⟩) := by
  obtain ⟨s,hrs,hs,d,hd,hball⟩ := actual_success_larger_ballMatch δ α n hn hα hdepth p hcomp hp
  refine ⟨s,hrs,hs,d,hd,?_⟩
  intro RI
  apply actual_finite_infinite_quotientBall_rooted_measured C p.1.1.1 p.1.1.2 hq hrep
    (F.realize ⟨forgetMark p.1.1.1,hq⟩).geometry _ RI ⟨s,hs.le⟩
  intro GF
  obtain ⟨e,he,hm⟩ := hball GF RI.regular.metric
  exact ⟨e,he,hm.map_eq⟩

end WP.V5.Brownian.BC.PhysicalOpenMargin
