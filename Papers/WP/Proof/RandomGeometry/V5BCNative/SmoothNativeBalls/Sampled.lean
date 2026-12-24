import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.NativeOpenBall
import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.ClosedRestriction

/-! The SAME actual larger native measured ball isometry restricts with
its exact point graph and has a two-way smooth ambient extension around
EVERY point of the smaller closed ball, including its boundary. -/
noncomputable section
set_option maxHeartbeats 2000000
open Set Metric Filter Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff NNReal
namespace WP.V5.Brownian.BC.SmoothNativeBalls
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open NativePuncturedAtlas QuotientLocalSmooth PhysicalOpenMargin
open WP.V5.MeasuredGeometry
open Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open RootPrefixGluing RootPrefixGeometry GraftRealizationProposal CoherentRootRealization
open WP.V5.Brownian.BC.Geometry

def NativeSmoothBallRelation (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) (x : OrbitSurface Γ) (y : OrbitSurface Δ) (r : ℝ≥0) : Prop :=
    ∃ er : closedBallSpace (quotientPointedAt C Γ x).toPointedMeasured r ≃ᵢ
        closedBallSpace (quotientPointedAt C Δ y).toPointedMeasured r,
      er (closedBallSpace (quotientPointedAt C Γ x).toPointedMeasured r).root=
        (closedBallSpace (quotientPointedAt C Δ y).toPointedMeasured r).root ∧
      (closedBallSpace (quotientPointedAt C Γ x).toPointedMeasured r).measure.map er=
        (closedBallSpace (quotientPointedAt C Δ y).toPointedMeasured r).measure ∧
      ∃ P : OpenPartialHomeomorph (OrbitSurface Γ) (OrbitSurface Δ),
        (∀ z : closedBallSpace (quotientPointedAt C Γ x).toPointedMeasured r,z.val∈P.source) ∧
        (∀ z : closedBallSpace (quotientPointedAt C Δ y).toPointedMeasured r,z.val∈P.target) ∧
        (∀ z : closedBallSpace (quotientPointedAt C Γ x).toPointedMeasured r,P z.val=(er z).val) ∧
        (∀ u∈P.source,∀ v∈P.source,
          quotientDistance Δ (P u) (P v)=quotientDistance Γ u v) ∧
        ∀ (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)),
          letI := nativeChartedSpace Γ lΓ
          letI := nativeChartedSpace Δ lΔ
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P P.source ∧
            ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P.symm P.target

lemma actual_native_ball_measured_smooth_restriction (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) (x : OrbitSurface Γ) (y : OrbitSurface Δ)
    (r s : ℝ≥0) (hrs : r < s)
    (hm : RootedMeasuredIsometry
      (closedBallSpace (quotientPointedAt C Γ x).toPointedMeasured s)
      (closedBallSpace (quotientPointedAt C Δ y).toPointedMeasured s)) :
    NativeSmoothBallRelation C Γ Δ x y r := by
  let X := (quotientPointedAt C Γ x).toPointedMeasured
  let Y := (quotientPointedAt C Δ y).toPointedMeasured
  let := metricSpaceFromSpecification Γ (C.geometry Γ)
  let := metricSpaceFromSpecification Δ (C.geometry Δ)
  obtain ⟨e,he,hem⟩ := hm
  obtain ⟨er,her,herm,honr⟩ := larger_ball_restrict_same_isometry X Y r s hrs.le e he hem
  have hs : 0 < (s : ℝ) := lt_of_le_of_lt r.property (show (r : ℝ) < s from hrs)
  obtain ⟨P,hP,hP',hon,hdist,hsm⟩ := native_closedBall_open_extension Γ Δ (C.geometry Γ) (C.geometry Δ)
    x y s hs e he
  refine ⟨er,her,herm,P,?_,?_,?_,hdist,hsm⟩
  · intro z
    rw [hP]
    exact lt_of_le_of_lt z.property (show (r : ℝ) < s from hrs)
  · intro z
    rw [hP']
    exact lt_of_le_of_lt z.property (show (r : ℝ) < s from hrs)
  · intro z
    have hz : z.val∈ball x (s : ℝ) := lt_of_le_of_lt z.property (show (r : ℝ) < s from hrs)
    exact (hon ⟨z.val,hz⟩).trans (honr z).symm


/-- A same-sample actual smooth measured ball, with finite original area
root and infinite stored graft root. This is a literal geometric property,
not a probability law, a measurable choice, or a Source result field. -/
def SmoothPhysicalSuccess (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (r : ℝ≥0) (p : CodeJoined) : Prop :=
  ∃ hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2,
    let RF := (F.realize ⟨forgetMark p.1.1.1,hq⟩).geometry
    ∃ d : CompleteDecoration,p.2.1=Sum.inr d ∧
      ∃ RI : GraftDevelopingRealization (infiniteGraftedData (attachSource d p.2.2)),
        ¬IsCofinite (actualGraftGroup RI.atlas RI.holonomy) ∧
        area (actualGraftGroup RI.atlas RI.holonomy) univ=⊤ ∧
        NativeSmoothBallRelation C (actualGroup RF.atlas RF.holonomy)
          (actualGraftGroup RI.atlas RI.holonomy)
          (projection (actualGroup RF.atlas RF.holonomy)
            (RF.atlas.chart (finiteMarkedVertex p.1.1.1) • p.1.1.1.2.2.2.2.val))
          (projection (actualGraftGroup RI.atlas RI.holonomy)
            (infiniteGraftedData (attachSource d p.2.2)).mark.2.2.val) r

lemma actual_physical_success_smooth (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (r : ℝ≥0) (p : CodeJoined)
    (h : PhysicalSuccess C F r p) : SmoothPhysicalSuccess C F r p := by
  obtain ⟨hq,s,hrs,hs,d,hd,RI,hnc,ha,hball⟩ := h
  refine ⟨hq,d,hd,RI,hnc,ha,?_⟩
  exact actual_native_ball_measured_smooth_restriction C _ _ _ _ r ⟨s,hs.le⟩ hrs hball

end WP.V5.Brownian.BC.SmoothNativeBalls
