import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeSidePairs.Pairs
import Papers.WP.Proof.Geometry.ActualNativeOppositeEndpoints.ActualNativeCatalogRadii
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Period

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
local instance nativeSideRadiiDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance nativeSideRadiiFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- Physical inward radius attached to the ORIGINAL formal slot and SAME
native caller. The sign is the actual side catalog, not an arbitrary choice. -/
def originalCatalogRadius (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (s : Fin k × Fin 2) : ℝ :=
  let a := (nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s
  FermiCollar.actualNativeCatalogRadius l.group F HS HD (p a.1) (hp a.1) b a.2

theorem original_catalog_radius_eq
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (s : Fin k × Fin 2) :
    originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s=
      if ((nativeSideSignature A T AC o X κ hκ l p hp)
        ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s)).2 then
        -FermiCollar.physicalTrimmingRadius (H.length (κ s.1)) b
      else FermiCollar.physicalTrimmingRadius (H.length (κ s.1)) b := by
  have hper := nativeBoundaryEquiv_period A T AC Cuts o X κ hκ l
    ((T.cut o).edgeVertex s) (p ((T.cut o).edgeVertex s))
    (hp ((T.cut o).edgeVertex s)) (e ((T.cut o).edgeVertex s))
    ((nativeBoundaryEquiv A T AC Cuts o X κ hκ l ((T.cut o).edgeVertex s)
      (p ((T.cut o).edgeVertex s)) (hp ((T.cut o).edgeVertex s))
      (e ((T.cut o).edgeVertex s))).symm ⟨s,rfl⟩)
  simp only [Equiv.apply_symm_apply] at hper
  change finiteCutBoundaryPeriod l.group F HS HD
    (p ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s).1)
    (hp ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s).1)
    ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm s).2=H.length (κ s.1) at hper
  unfold originalCatalogRadius
  dsimp only
  unfold FermiCollar.actualNativeCatalogRadius
  rw [hper]
  rfl

/-- The two ORIGINAL incidences are the two opposite physical radii,
including an edge whose incidences belong to the same component. -/
theorem original_edge_catalog_radii_opposite
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (i : Fin k) :
    originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b (i,0)=
      -originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b (i,1) := by
  rw [original_catalog_radius_eq,original_catalog_radius_eq]
  have hne := original_edge_sides_ne A T AC Cuts o X κ hκ l p hp hY e i
  generalize nativeSideSignature A T AC o X κ hκ l p hp
    ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm (i,0))=a at *
  generalize nativeSideSignature A T AC o X κ hκ l p hp
    ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm (i,1))=d at *
  cases ha : a.2 <;> cases hd : d.2 <;> simp_all

/-- Opposite observations count each physical endpoint exactly once. -/
theorem original_edge_endpoint_sum
    (p : Fin (T.cut o).components → ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (hY : ∀c,sourceImage B hc l F (p c)=(R c).point '' intrinsicInterior (R c).model)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (i : Fin k) (f : ℝ→ℝ) :
    f (originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b (i,0))+
      f (originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b (i,1))=
      f (FermiCollar.physicalTrimmingRadius (H.length (κ i)) b)+
        f (-FermiCollar.physicalTrimmingRadius (H.length (κ i)) b) := by
  rw [original_catalog_radius_eq,original_catalog_radius_eq]
  have hne := original_edge_sides_ne A T AC Cuts o X κ hκ l p hp hY e i
  generalize nativeSideSignature A T AC o X κ hκ l p hp
    ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm (i,0))=a at *
  generalize nativeSideSignature A T AC o X κ hκ l p hp
    ((nativeFormalSideEquiv A T AC Cuts o X κ hκ l p hp e).symm (i,1))=d at *
  cases ha : a.2 <;> cases hd : d.2 <;> simp_all [add_comm]

end WP.V5.Stage1.OriginalNativeSidePairs
