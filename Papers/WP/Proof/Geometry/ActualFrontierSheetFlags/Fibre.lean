import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.TubeData
import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.Injectivity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetFlags
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.FinitePrimitive

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface)) (s:Finset B.curves.Primitive)
  (z:ℍ) (hz:B.surface.project z∈carrier B s)
local notation "N" => catalogueNetwork B hc l s
variable [hConn:PreconnectedSpace (catalogueNetwork B hc l s).support]
  (hNon:2 ≤ s.card ∨ ∃gamma∈s,¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "K" => FiniteCut.pieceGroup l.group
  (CorePI1.actualBoundaryCut B hc l s z hz N (catalogueNetwork_support B hc l s) hNon) z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "G" => nativeGraph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "I" => PlaneFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
include hConn

/-- Genuine actual plane-frontier sheet fibre cardinality at most TWO,
away from the ORIGINAL finite graph vertices. All face and point
multiplicities are retained. The half-box assignment and injectivity are
proved internally; no fibre bound is an input. -/
theorem actual_plane_frontier_fibre_at_most_two
    (L:∀c:I,C(graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c.val,ℍ))
    (ho:∀c,IsOpenEmbedding (L c))
    (hL:∀c p,OrbitSurface.projection K (L c p)=J p.val)
    (a b c:FrontierSheets B hc l s z hz N (catalogueNetwork_support B hc l s) hNon L)
    (hab:(Q).model.surface.project a.2.val=(Q).model.surface.project b.2.val)
    (hac:(Q).model.surface.project a.2.val=(Q).model.surface.project c.2.val)
    (hn:(Q).point ((Q).model.surface.project a.2.val)∉(N).vertices) :a=b ∨ a=c ∨ b=c:=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  have hfront (d:FrontierSheets B hc l s z hz N (catalogueNetwork_support B hc l s) hNon L):
      d.2.val∈interior (Q).model.surface.domain ∧ (Q).model.surface.project d.2.val∈G:=
    plane_face_section_frontier_native_graph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
      d.1.val d.1.property (L d.1) (ho d.1) (hL d.1) d.2.property
  let p:=(Q).model.surface.project a.2.val
  obtain ⟨t,r,H,labels,hr,hcenter,hC,hF,hzero,hlabels⟩:=
    actual_regular_native_tube B hc l s z hz hNon p (hfront a).2 hn
  let F:ℝ×ℝ → (Q).model.surface.Point:=fun v=>(Q).model.surface.project (H v)
  have hp:∀v∈fullBox t r,OrbitSurface.projection K (H v)=J (F v):=by
    intro v hv
    exact (CorePI1.actualFullOrbitMap_project B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon _ (interior_subset (hC v hv))).symm
  have hpa:OrbitSurface.projection K a.2.val=J (F (t,0)):=
    (CorePI1.actualFullOrbitMap_project B hc l s z hz N (catalogueNetwork_support B hc l s) hNon _
      (interior_subset (hfront a).1)).symm.trans (congrArg J hcenter.symm)
  have hpb:OrbitSurface.projection K b.2.val=J (F (t,0)):=
    (CorePI1.actualFullOrbitMap_project B hc l s z hz N (catalogueNetwork_support B hc l s) hNon _
      (interior_subset (hfront b).1)).symm.trans (congrArg J (hab.symm.trans hcenter.symm))
  have hpc:OrbitSurface.projection K c.2.val=J (F (t,0)):=
    (CorePI1.actualFullOrbitMap_project B hc l s z hz N (catalogueNetwork_support B hc l s) hNon _
      (interior_subset (hfront c).1)).symm.trans (congrArg J (hac.symm.trans hcenter.symm))
  have hthree:=physical_frontier_three_preimages K J
    (actual_full_orbit_isometry B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).injective
    G (fun i:I=>i.val) Subtype.val_injective L hL F H t r hr hF hp hzero labels hlabels
    a.1 b.1 c.1 a.2.val b.2.val c.2.val a.2.property b.2.property c.2.property hpa hpb hpc
  have hext:∀d e:FrontierSheets B hc l s z hz N (catalogueNetwork_support B hc l s) hNon L,
      d.1=e.1 → d.2.val=e.2.val → d=e:=by
    rintro ⟨i,x⟩ ⟨j,y⟩ hij hxy
    cases hij
    have hxy':x=y:=Subtype.ext hxy
    cases hxy'
    rfl
  rcases hthree with h|h|h
  · exact Or.inl (hext a b h.1 h.2)
  · exact Or.inr (Or.inl (hext a c h.1 h.2))
  · exact Or.inr (Or.inr (hext b c h.1 h.2))

/-- The actual plane section is constructed by the existing proved
metric producer, rather than supplied as a new geometric source field. -/
def canonicalPlaneSection (c:I):C(graphFaceRegion B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon c.val,ℍ):=
  (actual_plane_face_metric_lift B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c.val c.property).choose

theorem canonicalPlaneSection_open (c:I):IsOpenEmbedding (canonicalPlaneSection B hc l s z hz hNon c):=
  (actual_plane_face_metric_lift B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c.val c.property).choose_spec.1

theorem canonicalPlaneSection_projection (c:I) (p:graphFaceRegion B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon c.val):
    OrbitSurface.projection K (canonicalPlaneSection B hc l s z hz hNon c p)=J p.val:=
  (actual_plane_face_metric_lift B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c.val c.property).choose_spec.2.1 p

/-- Same literal cardinality bound for the actually constructed family;
no incoming section, half-germ, flag or sheet-count premise remains. -/
theorem actual_canonical_plane_frontier_fibre_at_most_two
    (a b c:FrontierSheets B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
      (canonicalPlaneSection B hc l s z hz hNon))
    (hab:(Q).model.surface.project a.2.val=(Q).model.surface.project b.2.val)
    (hac:(Q).model.surface.project a.2.val=(Q).model.surface.project c.2.val)
    (hn:(Q).point ((Q).model.surface.project a.2.val)∉(N).vertices) :a=b ∨ a=c ∨ b=c:=
  actual_plane_frontier_fibre_at_most_two B hc l s z hz hNon
    (canonicalPlaneSection B hc l s z hz hNon) (canonicalPlaneSection_open B hc l s z hz hNon)
    (canonicalPlaneSection_projection B hc l s z hz hNon) a b c hab hac hn

end WP.V5.Stage1.SheetFlags
