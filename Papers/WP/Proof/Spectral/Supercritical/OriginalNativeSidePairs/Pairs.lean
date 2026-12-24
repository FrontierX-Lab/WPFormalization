import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeSidePairs.Signature

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.OriginalNativeSidePairs
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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
local instance nativeSidePairsDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance nativeSidePairsFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Full formal-slot equivalence for the GIVEN caller family and SAME completions.
No incidence is identified with its opposite. -/
def nativeFormalSideEquiv (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c)) :
    (Σc : Fin (T.cut o).components,ConnectedComponents
      (ConvexDomain.boundary (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c)))) ≃
      Fin k × Fin 2 :=
  (Equiv.sigmaCongrRight fun c=>nativeBoundaryEquiv A T AC Cuts o X κ hκ l c
    (p c) (hp c) (e c)).trans (Equiv.sigmaFiberEquiv (T.cut o).edgeVertex)

/-- Every original formal slot retains its true ambient primitive class. -/
theorem original_side_signature_primitive
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (s : Fin k × Fin 2) :
    ((nativeSideSignature A T AC o X κ hκ l p hp)
      ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s)).1.val=
      primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X (κ s.1)) := by
  change (boundaryComponentLift l.group F HS HD
    (p ((T.cut o).edgeVertex s)) (hp ((T.cut o).edgeVertex s))
    ((nativeBoundaryEquiv A T AC Cuts o X κ hκ l ((T.cut o).edgeVertex s)
      (p ((T.cut o).edgeVertex s)) (hp ((T.cut o).edgeVertex s))
      (e ((T.cut o).edgeVertex s))).symm ⟨s,rfl⟩)).val.1.val=_
  rw [native_boundary_original_ambient_label A T AC Cuts o X κ hκ l
    ((T.cut o).edgeVertex s) (p ((T.cut o).edgeVertex s))
    (hp ((T.cut o).edgeVertex s)) (e ((T.cut o).edgeVertex s))]
  simp only [Equiv.apply_symm_apply]

/-- The two original formal incidences of each cut have OPPOSITE actual
physical side Booleans, including self-paired/nonseparating cuts. -/
theorem original_edge_sides_ne
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c)) (i : Fin k) :
    ((nativeSideSignature A T AC o X κ hκ l p hp)
      ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm (i,0))).2≠
    ((nativeSideSignature A T AC o X κ hκ l p hp)
      ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm (i,1))).2 := by
  intro he
  have hfirst := (original_side_signature_primitive A T AC Cuts o X κ hκ l p hp e (i,0)).trans
    (original_side_signature_primitive A T AC Cuts o X κ hκ l p hp e (i,1)).symm
  have hsig := Prod.ext (Subtype.ext hfirst) he
  have hnative := nativeSideSignature_injective A T AC Cuts o X κ hκ l p hp hY hsig
  have hslot := (nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm.injective hnative
  have h01 : (0 : Fin 2)=1 := congrArg (fun t : Fin k × Fin 2=>t.2) hslot
  exact Fin.zero_ne_one h01

end WP.V5.Stage1.OriginalNativeSidePairs
