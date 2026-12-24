import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftQuotientBallTransfer.Pointed

/-! Actual original finite Code to full-q graft to physical orbit balls.
Only existing whole-carrier isometries/area/root identities are composed. -/
noncomputable section
open scoped NNReal
namespace WP.V5.Brownian.BC.GraftQuotientBallTransfer
open MeasureTheory Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.ProperZero

theorem actual_finite_infinite_quotientBall_eq (C : QuotientClassicalGeometry)
    (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (RF : DevelopingRealization (.inl (forgetMark q)))
    (g : GraftedData) (RI : GraftDevelopingRealization g) (r : ℝ≥0)
    (hballs : ∀ GF : GraftMetricRegularity (finiteGraftedData d),
      RootedMeasuredIsometry (closedBallSpace (graftPointed (finiteGraftedData d) GF) r)
        (closedBallSpace (graftPointed g RI.regular.metric) r)) :
    quotientBallAt C (actualGroup RF.atlas RF.holonomy)
        (projection (actualGroup RF.atlas RF.holonomy) (RF.atlas.chart (finiteMarkedVertex q) • q.2.2.2.2.val)) r=
      quotientBallAt C (actualGraftGroup RI.atlas RI.holonomy)
        (projection (actualGraftGroup RI.atlas RI.holonomy) g.mark.2.2.val) r := by
  obtain ⟨GF,eF,hmF,hrF⟩ := FiniteForestGeometry.actual_finite_representation_isometry q d hq hrep RF.regular
  have hFG : RootedMeasuredIsometry (codeMarkedPointed q RF) (graftPointed (finiteGraftedData d) GF) :=
    ⟨eF,hrF,hmF.map_eq⟩
  have hF := actual_code_realization_rooted_measure_isometry C q RF
  have hI := actual_realization_rooted_measure_isometry C g RI
  have hFP := measured_closedBall (measured_trans (measured_symm hF) hFG) r
  have hIP := measured_closedBall hI r
  have he := measured_trans hFP (measured_trans (hballs GF) hIP)
  exact Quot.sound he

end WP.V5.Brownian.BC.GraftQuotientBallTransfer
