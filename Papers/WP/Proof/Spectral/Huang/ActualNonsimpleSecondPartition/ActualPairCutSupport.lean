import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutLifts
import Papers.WP.Proof.Local.ActualCutFullSupport.Source
import Papers.WP.Proof.Local.HullComponents.Support

/-! The same closed hull of the two actual axes defines full filling
inside the cut and the original minimal ambient supporting carrier. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace WP.V5.NSSecond

open Set
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.OriginalBD
open FiniteCut.IntrinsicBoundary
open WP.V5.CutFillingPrimitive WP.V5.CutFullSupport
open WP.V5.Local.SupportConjugation WP.V5.Local.BoundaryWords WP.V5.Local.HullComponents
open WP.V5.Local.GraphOrbits
open scoped UpperHalfPlane MatrixGroups

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance pairSupportDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance pairSupportFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ cutOpen l.group F)

local notation "hf" => source_lift_finite_area B.surface hc l
local notation "Q" => originalPiece B hc l F hs hd z hz
local notation "S" => finiteCutQuotientSurface l.group hf F hs hd z hz
local notation "D" => pieceDomain l.group F z
local notation "U" => cutComponent l.group F z
local notation "I" => actualImage B l F z

private theorem original_pair_cut_projection (x : ℍ) (hx : x ∈ D) :
    (Q).point ((Q).model.surface.project x) = B.surface.project x := by
  change toAmbient B hc l F hs hd z hz ((S).project x) = B.surface.project x
  exact toAmbient_project B hc l F hs hd z hz x hx

private theorem original_pair_cut_project_interior (x : ℍ) (hx : x ∈ U) :
    (Q).model.surface.project x ∈ intrinsicInterior (Q).model := by
  let BN := borderedGeometry l.group F z hz hf hs hd
  change ULift.up ((S).project x) ∈ intrinsicInterior (liftBordered.{u, v} BN)
  apply (mem_liftInterior BN _).mpr
  change (S).project x ∈ (S).project '' interior D
  exact ⟨x,(pieceDomain_interior_eq_component l.group F z hz).symm.subset hx,rfl⟩

private theorem original_pair_cut_component_eq (X : Set ℍ)
    (hOpen : X ⊆ cutOpen l.group F) {x : ℍ} (hx : x ∈ U ∩ X) :
    connectedComponentIn X x = connectedComponentIn (U ∩ X) x := by
  have hCut : connectedComponentIn (cutOpen l.group F) x = U :=
    (connectedComponentIn_eq hx.1).symm
  have hSub : connectedComponentIn X x ⊆ U ∩ X := fun y hy =>
    ⟨hCut.subset (connectedComponentIn_mono x hOpen hy),connectedComponentIn_subset _ _ hy⟩
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.2) hSub)
    (connectedComponentIn_mono x inter_subset_right)

set_option quotPrecheck false in
local notation "imageOf(" p ")" => (p).point '' intrinsicInterior (p).model

set_option maxHeartbeats 2800000 in
-- The proof compares components and closed hulls across both quotient surface models.
open Classical in
/-- The two physical primitive lifts fill this exact original cut core iff
the actual minimal ambient supporting image is the image of the cut. -/
theorem actual_cut_pair_full_hull_iff_support_image
    (p : IntersectingPair B) (P : SupportingPieceData B {p.val.1.val,p.val.2.val})
    (a b : (Q).model.curves.Primitive)
    (ha : (Q).primitiveProjection a = p.val.1.val)
    (hb : (Q).primitiveProjection b = p.val.2.val) :
    graphHullFillsDomain (Q).model.surface
      (carrier (Q).model ({a, b} : Finset (Q).model.curves.Primitive)) ↔
      imageOf(P.piece) = imageOf(Q) := by
  let V := carrier (Q).model ({a,b} : Finset (Q).model.curves.Primitive)
  let A := ({p.val.1.val,p.val.2.val} : Finset B.curves.Primitive)
  let W := carrier B A
  let X := B.surface.project ⁻¹' W
  have hA : (Q).model.curves.trace a ⊆ intrinsicInterior (Q).model :=
    sourcePiece_nonsimple_interior B hc l F hs hd z hz a (ha.symm ▸ p.val.1.property)
  have hB : (Q).model.curves.trace b ⊆ intrinsicInterior (Q).model :=
    sourcePiece_nonsimple_interior B hc l F hs hd z hz b (hb.symm ▸ p.val.2.property)
  have hV : V = (Q).model.curves.trace a ∪ (Q).model.curves.trace b := by simp [V,carrier]
  have hW : W = B.curves.trace p.val.1.val ∪ B.curves.trace p.val.2.val := by simp [W,A,carrier]
  have hInt : V ⊆ intrinsicInterior (Q).model := hV.subset.trans (union_subset hA hB)
  have hMap : (Q).point '' V = W := by
    rw [hV,image_union,hW,← intrinsicPiece_trace_projection,← intrinsicPiece_trace_projection,ha,hb]
  have hImage : imageOf(Q) = I := originalPiece_image B hc l F hs hd z hz
  have hOpen : X ⊆ cutOpen l.group F := by
    apply Subset.trans _ (liftedImage_subset_cutOpen B hc l F z)
    intro x hx
    rw [← hImage]
    have h : B.surface.project x ∈ (Q).point '' V := hMap.symm.subset hx
    exact image_mono hInt h
  have hUp : upstairsGraph (Q).model.surface V = U ∩ X := by
    ext x
    constructor
    · rintro ⟨hxD,hxV⟩
      have h : (Q).point ((Q).model.surface.project x) ∈ (Q).point '' V :=
        mem_image_of_mem (Q).point hxV
      rw [hMap,original_pair_cut_projection B hc l F hs hd z hz x hxD] at h
      refine ⟨?_,h⟩
      exact (pieceDomain_inter_cutOpen l.group F z hz).subset ⟨hxD,hOpen h⟩
    · rintro ⟨hxU,hxX⟩
      have hxD : x ∈ D := subset_closure hxU
      have hxI := original_pair_cut_project_interior B hc l F hs hd z hz x hxU
      have hY : B.surface.project x ∈ (Q).point '' V := hMap.symm.subset hxX
      obtain ⟨y,hy,he⟩ := hY
      have hxy : y = (Q).model.surface.project x :=
        (Q).interior_injective (hInt hy) hxI
          (he.trans (original_pair_cut_projection B hc l F hs hd z hz x hxD).symm)
      refine ⟨hxD,?_⟩
      change (Q).model.surface.project x ∈ V
      exact hxy ▸ hy
  have hConn : IsPreconnected W := by
    rw [hW]
    exact IsPreconnected.union' (Set.not_disjoint_iff_nonempty_inter.mp p.property)
      (primitive_trace_preconnected B p.val.1.val) (primitive_trace_preconnected B p.val.2.val)
  change graphHullFillsDomain (Q).model.surface V ↔ _
  rw [graphHullFillsDomain_iff_point,hUp]
  constructor
  · rintro ⟨x,hx,hFull⟩
    have hComp := original_pair_cut_component_eq B l F z X hOpen hx
    rw [← hComp] at hFull
    let q : X := ⟨x,hx.2⟩
    let c := ConnectedComponents.mk q
    have hHull := component_hull_eq_support B hc A hConn P c
    rw [carrier_component_eq_componentIn B A c q rfl,hFull] at hHull
    rw [← hHull,hImage]
    change B.surface.project '' interior D = B.surface.project '' U
    rw [pieceDomain_interior_eq_component l.group F z hz]
  · intro hSame
    have hzImage : B.surface.project z ∈ I := ⟨z,mem_cutComponent l.group F z hz,rfl⟩
    have hzHull : z ∈ B.surface.project ⁻¹'
        (B.surface.project '' interior
          (closedGeodesicHull (liftedCarrierComponent B A P.liftComponent))) := by
      rw [← P.image_eq_hull,hSame,hImage]
      exact hzImage
    have hCover := projected_hull_preimage_eq_union B hc A hConn P.liftComponent
    obtain ⟨c,hzc⟩ := mem_iUnion.mp (hCover.subset hzHull)
    have hClosure := support_lift_closure_eq_hull B hc l A hConn P c z hzc
    rw [hSame,hImage,liftedImage_component B hc l F z hz] at hClosure
    have hHull : closedGeodesicHull (liftedCarrierComponent B A c) = D := hClosure.symm
    obtain ⟨q,hqc⟩ := ConnectedComponents.surjective_coe c
    have hqC : q.val ∈ liftedCarrierComponent B A c := ⟨q.property,hqc⟩
    have hqD : q.val ∈ D := hHull.subset (CoreCover.hull_contains _ hqC)
    have hqU : q.val ∈ U := (pieceDomain_inter_cutOpen l.group F z hz).subset ⟨hqD,hOpen q.property⟩
    refine ⟨q.val,⟨hqU,q.property⟩,?_⟩
    rw [← original_pair_cut_component_eq B l F z X hOpen ⟨hqU,q.property⟩,
      ← carrier_component_eq_componentIn B A c q hqc]
    exact hHull

end WP.V5.NSSecond
