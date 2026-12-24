import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Period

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
local instance originalSumDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance originalSumFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Reindex the ENTIRE native physical trace sum without discarding slots. -/
theorem native_boundary_tsum_reindex (c : Fin (T.cut o).components)
    (z : ℍ) (hz : z∈cutOpen l.group F)
    (e : SameImageCompletionData (Q z hz) (R c))
    (f : ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F z)
      (pieceDomain l.group F z)) → ℝ≥0∞) :
    (∑' s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c},
      f ((nativeBoundaryEquiv A T AC Cuts o X κ hκ l c z hz e).symm s))=∑' v,f v :=
  (nativeBoundaryEquiv A T AC Cuts o X κ hκ l c z hz e).symm.tsum_eq f

/-- Actual means are indexed by the original edge and its original side. -/
def originalEndpointMean (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (mu : ∀c,ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c))) → ℂ) (s : Fin k × Fin 2) : ℂ :=
  mu ((T.cut o).edgeVertex s)
    ((nativeBoundaryEquiv A T AC Cuts o X κ hκ l ((T.cut o).edgeVertex s)
      (p ((T.cut o).edgeVertex s)) (hp _) (e _)).symm ⟨s,rfl⟩)

theorem originalEndpointMean_incidence (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (mu : ∀c,ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c))) → ℂ)
    (c : Fin (T.cut o).components) (s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c}) :
    originalEndpointMean A T AC Cuts o X κ hκ l p hp e mu s.val=
      mu c ((nativeBoundaryEquiv A T AC Cuts o X κ hκ l c (p c) (hp c) (e c)).symm s) := by
  rcases s with ⟨s,hs⟩
  subst c
  rfl

/-- The native sum in the physical H1 trace estimate is exactly the
original full incidence sum, with the SAME vertex mean. -/
theorem original_endpoint_error_tsum (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (mu : ∀c,ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c))) → ℂ)
    (a : Fin (T.cut o).components → ℂ) (c : Fin (T.cut o).components) :
    (∑' s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c},
      ENNReal.ofReal (‖originalEndpointMean A T AC Cuts o X κ hκ l p hp e mu s.val-a c‖^2))=
      ∑' v,ENNReal.ofReal (‖mu c v-a c‖^2) := by
  simp_rw [originalEndpointMean_incidence A T AC Cuts o X κ hκ l p hp e mu c]
  exact native_boundary_tsum_reindex A T AC Cuts o X κ hκ l c (p c) (hp c) (e c)
    (fun v=>ENNReal.ofReal (‖mu c v-a c‖^2))

/-- Every formal incidence occurs once in its actual original component.
This includes loop edges with two incidences at the same vertex. -/
theorem original_incidence_sum (f : Fin k × Fin 2 → ℝ) :
    (∑c : Fin (T.cut o).components,
      ∑s : {s : Fin k × Fin 2 // (T.cut o).edgeVertex s=c},f s.val)=
      ∑s : Fin k × Fin 2,f s :=
  Fintype.sum_fiberwise (T.cut o).edgeVertex f

end WP.V5.Stage1.OriginalNativeBoundarySlots
