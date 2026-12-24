import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Equiv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.OriginalNativeBoundarySlots
open MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance originalPeriodDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance originalPeriodFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- EVERY native physical boundary has the exact original edge period
selected by the full formal incidence equivalence. -/
theorem nativeBoundaryEquiv_period (c : Fin (T.cut o).components)
    (z : ℍ) (hz : z∈cutOpen l.group F)
    (e : SameImageCompletionData (Q z hz) (R c))
    (v : ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F z)
      (pieceDomain l.group F z))) :
    finiteCutBoundaryPeriod l.group F HS HD z hz v=
      H.length (κ (nativeBoundaryEquiv A T AC Cuts o X κ hκ l c z hz e v).val.1) := by
  let j := (IntrinsicBoundary.physicalIndex l.group F z hz
    (source_lift_finite_area (B).surface hc l) HS HD).symm v
  have hlen := LeafNeighborhood.native_completion_slot_length A T AC Cuts o X κ hκ l c z hz e j
  have hnative : (Q z hz).model.curves.length ((Q z hz).boundary.curve j)=
      finiteCutBoundaryPeriod l.group F HS HD z hz v := by
    change (OriginalBD.borderedGeometry l.group F z hz
      (source_lift_finite_area (B).surface hc l) HS HD).curves.length
        ((IntrinsicBoundary.boundaryRealization l.group F z hz
          (source_lift_finite_area (B).surface hc l) HS HD).curve j)=_
    simpa only [finiteCutBoundaryPeriod,j,Equiv.apply_symm_apply] using
      IntrinsicBoundary.physicalCurve_period l.group F z hz
        (source_lift_finite_area (B).surface hc l) HS HD j
  rw [hnative] at hlen
  rw [←(R c).length_preserved,(Cuts.cut o X κ hκ).boundary_eq,A.length_eq] at hlen
  exact hlen

end WP.V5.Stage1.OriginalNativeBoundarySlots
