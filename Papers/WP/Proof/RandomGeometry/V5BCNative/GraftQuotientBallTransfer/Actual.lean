import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftQuotientBallTransfer.Balls

/-! The proved SAME original sample BallMatch gives equality of actual
compact physical quotient-ball classes. No Borel selection or law field. -/
noncomputable section
open scoped NNReal
namespace WP.V5.Brownian.BC.GraftQuotientBallTransfer
open MeasureTheory Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry

theorem actual_ballMatch_quotientBall_eq (C : QuotientClassicalGeometry)
    (p : CodeJoined) (r : ℝ) (hr : 0<r)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (hrep : FiniteMarkedForestRepresents p.1.1.1 p.1.1.2)
    (RF : DevelopingRealization (.inl (forgetMark p.1.1.1)))
    (hmatch : BallMatch r hr p) :
    ∃ d : CompleteDecoration,p.2.1=Sum.inr d ∧
      ∀ RI : GraftDevelopingRealization (infiniteGraftedData (attachSource d p.2.2)),
        quotientBallAt C (actualGroup RF.atlas RF.holonomy)
            (projection (actualGroup RF.atlas RF.holonomy)
              (RF.atlas.chart (finiteMarkedVertex p.1.1.1) • p.1.1.1.2.2.2.2.val)) ⟨r,hr.le⟩=
          quotientBallAt C (actualGraftGroup RI.atlas RI.holonomy)
            (projection (actualGraftGroup RI.atlas RI.holonomy)
              (infiniteGraftedData (attachSource d p.2.2)).mark.2.2.val) ⟨r,hr.le⟩ := by
  obtain ⟨d,hd,hball⟩ := hmatch
  refine ⟨d,hd,?_⟩
  intro RI
  apply actual_finite_infinite_quotientBall_eq C p.1.1.1 p.1.1.2 hq hrep RF _ RI ⟨r,hr.le⟩
  intro GF
  obtain ⟨e,he,hm⟩ := hball GF RI.regular.metric
  exact ⟨e,he,hm.map_eq⟩

/-- The finite endpoint is the original source realization of this SAME
strict finite Code, with its selected area point. No graft-R existence
premise for the finite endpoint is added. -/
theorem actual_source_ballMatch_quotientBall_eq (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (p : CodeJoined) (r : ℝ) (hr : 0<r)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (hrep : FiniteMarkedForestRepresents p.1.1.1 p.1.1.2) (hmatch : BallMatch r hr p) :
    let RF := (F.realize ⟨forgetMark p.1.1.1,hq⟩).geometry
    ∃ d : CompleteDecoration,p.2.1=Sum.inr d ∧
      ∀ RI : GraftDevelopingRealization (infiniteGraftedData (attachSource d p.2.2)),
        quotientBallAt C (actualGroup RF.atlas RF.holonomy)
            (projection (actualGroup RF.atlas RF.holonomy)
              (RF.atlas.chart (finiteMarkedVertex p.1.1.1) • p.1.1.1.2.2.2.2.val)) ⟨r,hr.le⟩=
          quotientBallAt C (actualGraftGroup RI.atlas RI.holonomy)
            (projection (actualGraftGroup RI.atlas RI.holonomy)
              (infiniteGraftedData (attachSource d p.2.2)).mark.2.2.val) ⟨r,hr.le⟩ :=
  actual_ballMatch_quotientBall_eq C p r hr hq hrep (F.realize ⟨forgetMark p.1.1.1,hq⟩).geometry hmatch

end WP.V5.Brownian.BC.GraftQuotientBallTransfer
