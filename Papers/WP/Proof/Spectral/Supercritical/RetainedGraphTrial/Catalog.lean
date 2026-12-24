import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeSidePairs.Pairs
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualCoreBaseline

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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


/-- The GIVEN original caller at each formal slot is the actual global
catalogue vertex of that SAME primitive-side signature. -/
theorem original_catalog_vertex
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (s : Fin k × Fin 2) :
    (originalNativeComponentsEquiv A T AC o X κ hκ l (Cuts.cut o X κ hκ) p hp hY)
        ((T.cut o).edgeVertex s)=
      ((MarkedCut.globalSideEquiv l.group F HS HD).symm
        ((nativeSideSignature A T AC o X κ hκ l p hp)
          ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s))).1 := by
  let v := (nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s
  let i := boundaryComponentLift l.group F HS HD (p v.1) (hp v.1) v.2
  change MarkedCut.factoryVertex l.group F (p v.1) (hp v.1)=
    ((MarkedCut.globalSideEquiv l.group F HS HD).symm
      (i.val.1,cutLiftSide l.group (p v.1) i.val.1.val i.val.2)).1
  exact FermiCollar.factoryVertex_eq_catalog_vertex l.group F HS HD i.val.1 _
    (p v.1) (hp v.1) i.val.2 i.property rfl

end WP.V5.Stage1.RetainedGraphTrial
