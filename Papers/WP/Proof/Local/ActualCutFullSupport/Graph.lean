import Papers.WP.Proof.Local.ActualCutFullSupport.Point
import Papers.WP.Proof.Local.NativeWordHull.FiniteWords
import Papers.WP.Proof.Local.NativeWordHull.CompactImage

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutFullSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Local.NativeCoreEmbedding
open WP.V5.Local.BoundaryWords
open WP.V5.Local.SupportConjugation WP.V5.Local.TupleAnnular WP.V5.Local.BasedCarrier WP.V5.Local.NativeCoreDeck
open WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance graphLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance graphLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group F)
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "S"=>FiniteCut.finiteCutQuotientSurface l.group HF F hs hd z hz
include h

theorem wordGraph_image {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S)) :
    toAmbient B hc l F hs hd z hz '' wordGraph (S) a=wordGraph B.surface a :=
  wordGraph_image_of_projection_commutes (S) B.surface (toAmbient B hc l F hs hd z hz)
    (toAmbient_project B hc l F hs hd z hz) (native_is_core B hc h l F hs hd z hz) a ha

theorem upstairs_graph_interior {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S)) :
    interior (S).domain ∩ (S).project ⁻¹' wordGraph (S) a=
      interior (S).domain ∩ B.surface.project ⁻¹' wordGraph B.surface a :=by
  ext x
  constructor
  · rintro ⟨hxI,hxG⟩
    change (S).project x∈wordGraph (S) a at hxG
    have hm:=Set.mem_image_of_mem (toAmbient B hc l F hs hd z hz) hxG
    rw [wordGraph_image B hc h l F hs hd z hz a ha,
      toAmbient_project B hc l F hs hd z hz x (interior_subset hxI)] at hm
    exact ⟨hxI,hm⟩
  · rintro ⟨hxI,hxG⟩
    have him:B.surface.project x∈toAmbient B hc l F hs hd z hz '' wordGraph (S) a:=by
      rwa [wordGraph_image B hc h l F hs hd z hz a ha]
    obtain ⟨q,hqG,hq⟩:=him
    have hpI:(S).project x∈(S).project '' interior (S).domain:=⟨x,hxI,rfl⟩
    have hpY:B.surface.project x∈actualImage B l F z:=by
      rw [←toAmbient_image_interior B hc l F hs hd z hz]
      exact ⟨_,hpI,toAmbient_project B hc l F hs hd z hz x (interior_subset hxI)⟩
    have hqI:q∈(S).project '' interior (S).domain:=by
      rw [←toAmbient_preimage_interior B hc l F hs hd z hz]
      change toAmbient B hc l F hs hd z hz q∈actualImage B l F z
      rwa [hq]
    have he:q=(S).project x:=toAmbient_interior_injective B hc l F hs hd z hz hqI hpI
      (hq.trans (toAmbient_project B hc l F hs hd z hz x (interior_subset hxI)).symm)
    refine ⟨hxI,?_⟩
    change (S).project x∈wordGraph (S) a
    exact he ▸ hqG

theorem image_clopen_in_wordGraph {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S)) :
    IsClopen {p:wordGraph B.surface a|p.val∈actualImage B l F z} :=by
  let BN:=FiniteCut.OriginalBD.borderedGeometry l.group F z hz HF hs hd
  let hn:=WP.V5.ActualCutFibre.actual_regularity (sourceGroup B.surface h) l F z HF hs hd hz
  have hCore:=native_is_core B hc h l F hs hd z hz
  obtain ⟨E⟩:=WP.V5.Local.BasedCarrier.exists_wordRootFamily (sourceGroup (S) hn)
    (shortBasedWords a) (fun w hw=>shortBasedWords_mem_group a _ ha w hw)
  let G:=coreClosedWordCatalog (S) BN.curves hn hCore (shortBasedWords a) E
  have hTr:carrier BN G=wordGraph (S) a:=coreClosedWordCatalog_trace (S) BN.curves hn hCore (shortBasedWords a) E
  let f:=toAmbient B hc l F hs hd z hz
  have hf:Continuous f:=(sourceIsometry B.surface hc l).continuous.comp
    (FiniteCut.closedPieceAmbientMap_continuous l.group F z)
  have hpre:f ⁻¹' actualImage B l F z=intrinsicInterior BN:=toAmbient_preimage_interior B hc l F hs hd z hz
  apply WP.V5.Local.NativeWordHull.compact_partition_image_clopen f hf
    (interiorTraceGraph BN G) (boundaryTraceGraph BN G) (carrier_isCompact BN _) (carrier_isCompact BN _)
  · rw [←image_union,←carrier_partition,hTr]
    exact wordGraph_image B hc h l F hs hd z hz a ha
  · intro x hx
    change x∈f ⁻¹' actualImage B l F z
    rw [hpre]
    exact interiorTraceGraph_subset BN G hx
  · intro x hx hi
    have hxI:x∈intrinsicInterior BN:=hpre.subset hi
    exact Set.disjoint_left.mp (intrinsicInterior_disjoint_intrinsicBoundary BN) hxI (boundaryTraceGraph_subset BN G hx)
end WP.V5.CutFullSupport
