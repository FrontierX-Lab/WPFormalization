import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.ActualLeaves
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Factory
import Papers.WP.Proof.External.IntrinsicCompletionClassics

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.LeafNeighborhood
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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
local instance nativeCompletionDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance nativeCompletionFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "E" => sourceIsometry (BorderedGeometry.surface (A.model g n X)) hc l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "HF" => source_lift_finite_area (BorderedGeometry.surface (A.model g n X)) hc l
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀

/-- The true native completion is identified with THIS original component,
using the approved ordinary intrinsic path-length completion theorem on both
actual region/boundary records. No old T numeric tag is used as a native tag. -/
theorem exists_original_component_native_completion (c : Fin (T.cut o).components) :
    ∃ (z : ℍ) (hz : z∈cutOpen l.group F),
      sourceImage B hc l F z=(R c).point '' intrinsicInterior (R c).model ∧
      Nonempty (SameImageCompletionData (Q z hz) (R c)) := by
  obtain ⟨z,hz,hY⟩:=exists_original_component_native_image A T AC o X κ hκ l
    (Cuts.cut o X κ hκ) c
  have hQY : (Q z hz).point '' intrinsicInterior (Q z hz).model=
      (R c).point '' intrinsicInterior (R c).model := by
    dsimp only [IntrinsicULift.sourceFiniteCutPiece]
    rw [IntrinsicULift.sourcePiece_image]
    change (E) '' (closedPieceAmbientMap l.group F z ''
      intrinsicInterior (OriginalBD.borderedGeometry l.group F z hz HF HS HD))=_
    rw [IntrinsicBoundary.ambient_image_interior]
    exact hY
  have hI : (intrinsicInterior (Q z hz).model).Nonempty := by
    refine ⟨(Q z hz).model.surface.project z,z,?_,rfl⟩
    change z∈interior (pieceDomain l.group F z)
    rw [pieceDomain_interior_eq_component l.group F z hz]
    exact mem_cutComponent l.group F z hz
  exact ⟨z,hz,hY,WP.Geometry.Classical.same_image_intrinsic_completion B hc (Q z hz) (R c)
    (IntrinsicULift.sourceFiniteCutPiece_region B hc l F₀ HS₀ HD₀ z hz)
    (IntrinsicULift.sourceFiniteCutPiece_boundaryData B hc l F₀ HS₀ HD₀ z hz)
    (Cuts.region o X κ hκ c) (Cuts.boundary o X κ hκ c) hI hQY⟩

/-- Full ORIGINAL point injection transfers to the complete subgroup
quotient on its true closed core. The ambient restricted metric is unused. -/
theorem ambient_core_injective_of_completion (c : Fin (T.cut o).components)
    (z : ℍ) (hz : z∈cutOpen l.group F)
    (e : SameImageCompletionData (Q z hz) (R c))
    (hR : Function.Injective (R c).point) :
    InjOn (ambientMap l.group F z) (CutNeighborhood.coreImage l.group F z) := by
  intro q hq r hr he
  let p : (Q z hz).model.surface.Point:=ULift.up ⟨q,hq⟩
  let s : (Q z hz).model.surface.Point:=ULift.up ⟨r,hr⟩
  have hp : (R c).point (e.point p)=(R c).point (e.point s) := by
    rw [e.ambient,e.ambient]
    exact congrArg (E) he
  exact congrArg (fun p : (Q z hz).model.surface.Point=>p.down.val)
    (e.point.injective (hR hp))

/-- The FULL closed native core image equals the original component's
FULL point range. Completeness is used through the actual full isometry. -/
theorem ambient_core_range_of_completion (c : Fin (T.cut o).components)
    (z : ℍ) (hz : z∈cutOpen l.group F)
    (e : SameImageCompletionData (Q z hz) (R c)) :
    (E) '' (ambientMap l.group F z '' CutNeighborhood.coreImage l.group F z)=range (R c).point := by
  ext p
  constructor
  · rintro ⟨q,⟨r,hr,rfl⟩,rfl⟩
    let s : (Q z hz).model.surface.Point:=ULift.up ⟨r,hr⟩
    exact ⟨e.point s,e.ambient s⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨s,rfl⟩:=e.point.surjective q
    exact ⟨ambientMap l.group F z s.down.val,⟨s.down.val,s.down.property,rfl⟩,(e.ambient s).symm⟩

end WP.V5.Stage1.LeafNeighborhood
