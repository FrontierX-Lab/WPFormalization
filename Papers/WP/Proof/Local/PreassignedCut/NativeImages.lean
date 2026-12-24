import Papers.WP.Proof.Local.NativeWordHull.CompactImage
import Papers.WP.Proof.Local.NativeCoreEmbedding.Trace
import Papers.WP.Proof.Local.NativeWordHull.FiniteWords
import Papers.WP.Proof.Local.NativeWordHull.ClopenComponents
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageTransporter

/-! Generic actual finite-cut source maps. The previous reference-only
word-graph construction is reused at its genuine complete boundary cut,
without requiring a preassigned physical-carrier presentation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Local.NativeCoreEmbedding WP.V5.Local.NativeWordHull WP.V5.Local.BasedCarrier
open WP.V5.Local.NativeCoreDeck
open WP.V5.Local.CoreSL
open WP.V5.Local.TupleAnnular WP.V5.Local.SupportConjugation WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance nativeImagesDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance nativeImagesFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z∈cutOpen l.group F)
local notation "HF" => source_lift_finite_area B.surface hc l
local notation "S" => finiteCutQuotientSurface l.group HF F hs hd z hz
local notation "BC" => OriginalBD.borderedGeometry l.group F z hz HF hs hd

def sourcePoint : (S).Point→B.surface.Point :=
  fun p=>sourceIsometry B.surface hc l (closedPieceAmbientMap l.group F z p)

def sourceImage : Set B.surface.Point :=
  sourceIsometry B.surface hc l '' ambientComponentImage l.group F z

theorem sourcePoint_project (x : ℍ) (hx : x∈(S).domain) :
    sourcePoint B hc l F hs hd z hz ((S).project x)=B.surface.project x := by
  change sourceIsometry B.surface hc l (closedPieceAmbientMap l.group F z ((S).project x))=_
  rw [finiteCutQuotientSurface_ambient_project l.group HF F hs hd z hz x hx,
    WP.V5.Stage1.CoherentLift.sourceIsometry_projection]

theorem sourceImage_eq : sourceImage B hc l F z=B.surface.project '' cutComponent l.group F z := by
  change sourceIsometry B.surface hc l '' (OrbitSurface.projection l.group '' cutComponent l.group F z)=_
  rw [image_image]
  rfl

theorem sourcePoint_image_interior :
    sourcePoint B hc l F hs hd z hz '' WP.External.ShortFillingGeometry.intrinsicInterior BC=sourceImage B hc l F z := by
  rw [WP.External.ShortFillingGeometry.intrinsicInterior,image_image,sourceImage_eq B hc l F]
  calc
    _ = B.surface.project '' interior (S).domain := by
      apply Set.image_congr
      intro x hx
      exact sourcePoint_project B hc l F hs hd z hz x (interior_subset hx)
    _ = _ := by rw [finiteCutQuotientSurface_domain,pieceDomain_interior_eq_component l.group F z hz]

/-- Boundary points cannot totalize into the actual open ambient piece. -/
theorem sourcePoint_preimage_image :
    (sourcePoint B hc l F hs hd z hz) ⁻¹' sourceImage B hc l F z=WP.External.ShortFillingGeometry.intrinsicInterior BC := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hxD,hxp⟩:=(S).surjective_on_domain p
    have hxY : B.surface.project x∈sourceImage B hc l F z := by
      rw [←sourcePoint_project B hc l F hs hd z hz x hxD,hxp]
      exact hp
    obtain ⟨q,hq,he⟩:=hxY
    have heSL : q=OrbitSurface.projection l.group x :=
      (sourceIsometry B.surface hc l).injective (he.trans (WP.V5.Stage1.CoherentLift.sourceIsometry_projection B.surface hc l x).symm)
    have hxOpen : x∈cutOpen l.group F := ambient_preimage_subset_cutOpen l.group F z (show OrbitSurface.projection l.group x∈ambientComponentImage l.group F z from heSL ▸ hq)
    have hxU := (pieceDomain_inter_cutOpen l.group F z hz).subset ⟨hxD,hxOpen⟩
    refine ⟨x,?_,hxp⟩
    change x∈interior (pieceDomain l.group F z)
    rwa [pieceDomain_interior_eq_component l.group F z hz]
  · intro hp
    have he:=mem_image_of_mem (sourcePoint B hc l F hs hd z hz) hp
    rwa [sourcePoint_image_interior] at he

theorem sourcePoint_continuous : Continuous (sourcePoint B hc l F hs hd z hz) :=
  (sourceIsometry B.surface hc l).continuous.comp (closedPieceAmbientMap_continuous l.group F z)

theorem sourcePoint_wordGraph_image
    (hCore : (finiteCutQuotientSurface l.group HF F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group HF F hs hd z hz)))
    {j : ℕ} (a : Fin j→PSL2) (ha : ∀i,a i∈sourceDeck S) :
    sourcePoint B hc l F hs hd z hz '' wordGraph S a=wordGraph B.surface a :=
  wordGraph_image_of_projection_commutes S B.surface (sourcePoint B hc l F hs hd z hz)
    (sourcePoint_project B hc l F hs hd z hz) hCore a ha

/-- The genuine finite compact native interior/boundary graph partition
makes the ambient word support clopen, with no support-event field. -/
theorem sourceImage_clopen_wordGraph
    (hS : DeckRegularity S)
    (hCore : (finiteCutQuotientSurface l.group HF F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group HF F hs hd z hz)))
    {j : ℕ} (a : Fin j→PSL2) (ha : ∀i,a i∈sourceDeck S) :
    IsClopen {p:wordGraph B.surface a | p.val∈sourceImage B hc l F z} := by
  obtain ⟨E⟩:=exists_wordRootFamily (sourceGroup S hS) (shortBasedWords a)
    (fun w hw=>shortBasedWords_mem_group a _ ha w hw)
  let G:=coreClosedWordCatalog S (BC).curves hS hCore (shortBasedWords a) E
  have hTr : carrier BC G=wordGraph S a := coreClosedWordCatalog_trace S (BC).curves hS hCore _ E
  let f:=sourcePoint B hc l F hs hd z hz
  apply compact_partition_image_clopen f (sourcePoint_continuous B hc l F hs hd z hz)
    (interiorTraceGraph BC G) (boundaryTraceGraph BC G) (carrier_isCompact BC _) (carrier_isCompact BC _)
  · rw [←image_union,←carrier_partition,hTr]
    exact sourcePoint_wordGraph_image B hc l F hs hd z hz hCore a ha
  · intro x hx
    change x∈f ⁻¹' sourceImage B hc l F z
    rw [sourcePoint_preimage_image]
    exact interiorTraceGraph_subset BC G hx
  · intro x hx hi
    have hxI : x∈WP.External.ShortFillingGeometry.intrinsicInterior BC := (sourcePoint_preimage_image B hc l F hs hd z hz).subset hi
    exact Set.disjoint_left.mp (intrinsicInterior_disjoint_intrinsicBoundary BC) hxI
      (boundaryTraceGraph_subset BC G hx)

end WP.V5.PreassignedCut
