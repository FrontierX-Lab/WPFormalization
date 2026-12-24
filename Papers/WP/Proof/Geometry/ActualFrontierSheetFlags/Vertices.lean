import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.Fibre
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetFlags
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.FinitePrimitive

/-- A finite set of original quotient points has a countable TRUE
upstairs preimage, with no bound on its fibres or graph valences. -/
theorem finite_quotient_preimage_countable
    (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (T:Set (OrbitSurface Γ)) (hT:T.Finite) :
    (OrbitSurface.projection Γ ⁻¹' T).Countable:=by
  have hf (p:OrbitSurface Γ):(OrbitSurface.projection Γ ⁻¹' {p}).Countable:=by
    obtain ⟨x,rfl⟩:=OrbitSurface.projection_surjective Γ p
    have he:OrbitSurface.projection Γ ⁻¹' {OrbitSurface.projection Γ x}=range (fun g:Γ=>g • x):=by
      ext y
      change OrbitSurface.projection Γ y=OrbitSurface.projection Γ x ↔ ∃g:Γ,g • x=y
      exact eq_comm.trans (OrbitSurface.projection_eq_iff Γ x y)
    rw [he]
    exact countable_range _
  have he:OrbitSurface.projection Γ ⁻¹' T=⋃p∈T,OrbitSurface.projection Γ ⁻¹' {p}:=by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_singleton_iff,exists_prop]
    exact ⟨fun h=>⟨OrbitSurface.projection Γ x,h,rfl⟩,fun ⟨p,hp,hxp⟩=>hxp ▸ hp⟩
  rw [he]
  exact hT.countable.biUnion (fun p _=>hf p)

theorem finite_quotient_preimage_hausdorff_one_zero
    (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (T:Set (OrbitSurface Γ)) (hT:T.Finite) :
    (Measure.hausdorffMeasure 1:Measure ℍ) (OrbitSurface.projection Γ ⁻¹' T)=0:=by
  let _ :=Measure.nullSingletonClass_hausdorff ℍ (show (0:ℝ)<1 by norm_num)
  exact (finite_quotient_preimage_countable Γ T hT).measure_zero _

/-- Finite native exceptions have countable preimages also in the TRUE
component quotient, not merely among universal H2 representatives. -/
theorem finite_inclusion_preimage_countable
    (Γ H:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] (hle:H≤Γ)
    (T:Set (OrbitSurface Γ)) (hT:T.Finite) :
    (SubgroupLoops.inclusion H Γ hle ⁻¹' T).Countable:=by
  have he:SubgroupLoops.inclusion H Γ hle ⁻¹' T=
      OrbitSurface.projection H '' (OrbitSurface.projection Γ ⁻¹' T):=by
    ext q
    constructor
    · intro hq
      obtain ⟨w,rfl⟩:=OrbitSurface.projection_surjective H q
      exact ⟨w,hq,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact hw
  rw [he]
  exact (finite_quotient_preimage_countable Γ T hT).image (OrbitSurface.projection H)

theorem finite_inclusion_preimage_hausdorff_one_zero
    (Γ H:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [DiscreteTopology H] [IsCancelSMul H ℍ]
    (hle:H≤Γ) (T:Set (OrbitSurface Γ)) (hT:T.Finite) :
    (Measure.hausdorffMeasure 1:Measure (OrbitSurface H)) (SubgroupLoops.inclusion H Γ hle ⁻¹' T)=0:=by
  let _ :=Measure.nullSingletonClass_hausdorff (OrbitSurface H) (show (0:ℝ)<1 by norm_num)
  exact (finite_inclusion_preimage_countable Γ H hle T hT).measure_zero _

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
include hConn

/-- The actual native vertex exception set, retaining original graph
vertices without asserting valence at most two at any vertex. -/
def nativeVertices:Set (Q).model.surface.Point:=G ∩ (Q).point ⁻¹' ((N).vertices:Set B.surface.Point)

theorem nativeVertices_finite:(nativeVertices B hc l s z hz hNon).Finite:=by
  let V:Set (N).support:={p|(p.val∈(N).vertices)}
  have hV:V.Finite:=((N).vertices.finite_toSet).preimage Subtype.val_injective.injOn
  apply (hV.image (CorePI1.actualCarrierPoint B hc l s z hz N (catalogueNetwork_support B hc l s) hNon)).subset
  rintro p ⟨hpG,hpv⟩
  obtain ⟨q,hq⟩:=hpG
  refine ⟨q,?_,hq⟩
  change q.val∈(N).vertices
  have hpoint:=congrArg (Q).point hq
  rw [CorePI1.actualCarrierPoint_ambient] at hpoint
  exact hpoint.symm ▸ hpv

theorem nativeVertices_hausdorff_one_zero:
    (Measure.hausdorffMeasure 1:Measure (Q).model.surface.Point) (nativeVertices B hc l s z hz hNon)=0:=by
  let _ :=Measure.nullSingletonClass_hausdorff (Q).model.surface.Point (show (0:ℝ)<1 by norm_num)
  exact (nativeVertices_finite B hc l s z hz hNon).measure_zero _

/-- In EACH actual plane source, the excluded vertex sheets themselves
have H1 measure zero. No finiteness of a vertex's sheet multiplicity is
assumed or inferred from its finite target set. -/
theorem actual_plane_vertex_frontier_hausdorff_one_zero
    (c:PlaneFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon)
    (L:C(graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c.val,ℍ))
    (ho:IsOpenEmbedding L) (hL:∀p,OrbitSurface.projection K (L p)=J p.val) :
    (Measure.hausdorffMeasure 1:Measure ℍ)
      {x|x∈frontier (range L) ∧ (Q).point ((Q).model.surface.project x)∈(N).vertices}=0:=by
  let _ :DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ :IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  let T:Set (OrbitSurface K):=J '' nativeVertices B hc l s z hz hNon
  have hT:T.Finite:=(nativeVertices_finite B hc l s z hz hNon).image J
  have hzero:=finite_quotient_preimage_hausdorff_one_zero K T hT
  apply measure_mono_null (t:=OrbitSurface.projection K ⁻¹' T) ?_ hzero
  rintro x ⟨hx,hxv⟩
  obtain ⟨hxD,hxG⟩:=plane_face_section_frontier_native_graph B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon c.val c.property L ho hL hx
  refine ⟨(Q).model.surface.project x,⟨hxG,hxv⟩,?_⟩
  exact CorePI1.actualFullOrbitMap_project B hc l s z hz N (catalogueNetwork_support B hc l s) hNon x (interior_subset hxD)

end WP.V5.Stage1.SheetFlags
