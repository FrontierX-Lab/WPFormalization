import Papers.WP.Proof.Local.PreassignedCut.NativeImages
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

/-! Whole ambient graph components for ANY genuine finite cut. Native
fullness is transported through actual covering maps and the true compact
interior/boundary partition, not a carrier assignment or support field. -/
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
open WP.V5.Local.TupleAnnular WP.V5.Local.SupportConjugation WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance nativeComponentsDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance nativeComponentsFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z∈cutOpen l.group F)
local notation "HF" => source_lift_finite_area B.surface hc l
local notation "S" => finiteCutQuotientSurface l.group HF F hs hd z hz
local notation "BC" => OriginalBD.borderedGeometry l.group F z hz HF hs hd

theorem sourcePoint_interior_injective :
    InjOn (sourcePoint B hc l F hs hd z hz)
      (WP.External.ShortFillingGeometry.intrinsicInterior BC) := by
  intro p hp q hq he
  exact IntrinsicBoundary.ambient_interior_injective l.group F z hz HF hs hd hp hq
    ((sourceIsometry B.surface hc l).injective he)

theorem sourceImage_preimage_cutOpen :
    B.surface.project ⁻¹' sourceImage B hc l F z⊆cutOpen l.group F := by
  rintro x ⟨q,hq,he⟩
  have hqπ : q=OrbitSurface.projection l.group x :=
    (sourceIsometry B.surface hc l).injective
      (he.trans (WP.V5.Stage1.CoherentLift.sourceIsometry_projection B.surface hc l x).symm)
  exact ambient_preimage_subset_cutOpen l.group F z
    (show OrbitSurface.projection l.group x∈ambientComponentImage l.group F z from hqπ ▸ hq)

theorem source_upstairs_interior_wordGraph
    (hCore : (finiteCutQuotientSurface l.group HF F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group HF F hs hd z hz)))
    {j : ℕ} (a : Fin j→PSL2) (ha : ∀i,a i∈sourceDeck S) :
    interior (S).domain∩(S).project ⁻¹' wordGraph S a=
      interior (S).domain∩B.surface.project ⁻¹' wordGraph B.surface a := by
  ext x
  constructor
  · rintro ⟨hxI,hxG⟩
    change (S).project x∈wordGraph S a at hxG
    have hm:=mem_image_of_mem (sourcePoint B hc l F hs hd z hz) hxG
    rw [sourcePoint_wordGraph_image B hc l F hs hd z hz hCore a ha,
      sourcePoint_project B hc l F hs hd z hz x (interior_subset hxI)] at hm
    exact ⟨hxI,hm⟩
  · rintro ⟨hxI,hxG⟩
    have hm : B.surface.project x∈sourcePoint B hc l F hs hd z hz '' wordGraph S a := by
      rwa [sourcePoint_wordGraph_image B hc l F hs hd z hz hCore a ha]
    obtain ⟨q,hqG,hq⟩:=hm
    have hpI : (S).project x∈WP.External.ShortFillingGeometry.intrinsicInterior BC := ⟨x,hxI,rfl⟩
    have hxY : B.surface.project x∈sourceImage B hc l F z := by
      rw [←sourcePoint_image_interior B hc l F hs hd z hz]
      exact ⟨_,hpI,sourcePoint_project B hc l F hs hd z hz x (interior_subset hxI)⟩
    have hqI : q∈WP.External.ShortFillingGeometry.intrinsicInterior BC := by
      rw [←sourcePoint_preimage_image B hc l F hs hd z hz]
      change sourcePoint B hc l F hs hd z hz q∈sourceImage B hc l F z
      rw [hq]
      exact hxY
    have heq : q=(S).project x := sourcePoint_interior_injective B hc l F hs hd z hz hqI hpI
      (hq.trans (sourcePoint_project B hc l F hs hd z hz x (interior_subset hxI)).symm)
    refine ⟨hxI,?_⟩
    change (S).project x∈wordGraph S a
    exact heq ▸ hqG

theorem source_word_component_eq
    (hS : DeckRegularity S)
    (hCore : (finiteCutQuotientSurface l.group HF F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group HF F hs hd z hz)))
    {j : ℕ} (a : Fin j→PSL2) (ha : ∀i,a i∈sourceDeck S)
    (p : ℍ) (hpI : p∈interior (S).domain) (hpG : p∈B.surface.project ⁻¹' wordGraph B.surface a) :
    connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) p=
      connectedComponentIn (interior (S).domain∩B.surface.project ⁻¹' wordGraph B.surface a) p := by
  let G:=B.surface.project ⁻¹' wordGraph B.surface a
  let f:G→wordGraph B.surface a:=fun x=>⟨B.surface.project x.val,x.property⟩
  have hf : Continuous f:=((CoreCover.source_projection_continuous B.surface hc).comp
    continuous_subtype_val).subtype_mk _
  have hClopen : IsClopen {x:G | x.val∈B.surface.project ⁻¹' sourceImage B hc l F z}:=
    (sourceImage_clopen_wordGraph B hc l F hs hd z hz hS hCore a ha).preimage hf
  have hpU : p∈cutComponent l.group F z := by
    change p∈interior (pieceDomain l.group F z) at hpI
    rwa [pieceDomain_interior_eq_component l.group F z hz] at hpI
  have hpY : p∈B.surface.project ⁻¹' sourceImage B hc l F z := by
    rw [sourceImage_eq B hc l F z]
    exact ⟨p,hpU,rfl⟩
  have hSY:=graph_component_subset_clopen G _ hClopen p hpG hpY
  have hSC : connectedComponentIn G p⊆cutComponent l.group F z := by
    rw [cutComponent_eq_of_mem l.group F z p hpU]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hpG) (hSY.trans (sourceImage_preimage_cutOpen B hc l F z))
  have hSI : connectedComponentIn G p⊆interior (S).domain := by
    change connectedComponentIn G p⊆interior (pieceDomain l.group F z)
    rwa [pieceDomain_interior_eq_component l.group F z hz]
  apply le_antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hpG)
      (fun x hx=>⟨hSI hx,connectedComponentIn_subset G p hx⟩)
  · exact connectedComponentIn_mono p inter_subset_right

/-- Native full support determines the entire projected hull of one WHOLE
original ambient word-graph component, for an arbitrary true finite cut. -/
theorem source_full_ambient_hull
    (hS : DeckRegularity S)
    (hCore : (finiteCutQuotientSurface l.group HF F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group HF F hs hd z hz)))
    {j : ℕ} (a : Fin j→PSL2) (ha : ∀i,a i∈sourceDeck S)
    (hFull : wordHullFillsDomain S a) :
    ∃p∈interior (S).domain∩B.surface.project ⁻¹' wordGraph B.surface a,
      B.surface.project '' interior (closedGeodesicHull
        (connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) p))=
          sourceImage B hc l F z := by
  have he:=finiteCut_word_hull_iff_interior l.group HF F hs hd z hz hS hCore a ha
  rw [source_upstairs_interior_wordGraph B hc l F hs hd z hz hCore a ha] at he
  obtain ⟨p,hp,hHull⟩:=he.mp hFull
  refine ⟨p,hp,?_⟩
  rw [source_word_component_eq B hc l F hs hd z hz hS hCore a ha p hp.1 hp.2,hHull,
    sourceImage_eq B hc l F z,finiteCutQuotientSurface_domain,
    pieceDomain_interior_eq_component l.group F z hz]

end WP.V5.PreassignedCut
