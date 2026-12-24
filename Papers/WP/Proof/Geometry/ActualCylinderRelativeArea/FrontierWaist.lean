import Papers.WP.Proof.Geometry.ActualCylinderCompact.FrontierCuff
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.CuffGenerator
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.AxisWaist
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.NativeOpen
import Papers.WP.Proof.Critical.PantsClusterDomain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CylinderArea
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric
open WP.V5.Stage1.CyclicFrontier
open WP.V5.Stage1.NativeFaceConvex
open WP.V5.Stage1.NativeCusp WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CyclicMetric

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "D" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Every actual non-graph frontier lift lies on the SAME normalized
physical waist, for ONE generator with its ORIGINAL physical period.
This is pointwise vanishing, not a zero-H1 claim about the cuff. -/
theorem actual_boundary_face_frontier_waist
    (c:graphFaces B hc l s z hz N hN hNon)
    (e:(LoopCircle × Ici (0:ℝ))≃ₜgraphFaceRegion B hc l s z hz N hN hNon c)
    (j:Fin (Q).model.boundaries)
    (hj:range (fun v:LoopCircle=>(e (v,⟨0,by simp⟩)).val)=
      (Q).model.curves.trace ((Q).boundary.curve j))
    (x:ℍ) (hx:OrbitSurface.projection K x∈J '' graphFaceRegion B hc l s z hz N hN hNon c):
    let C:=graphFaceRegion B hc l s z hz N hN hNon c
    let H:=WP.V5.Stage1.CyclicMetric.componentGroup K (J '' C) x
    let A:=OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' C)) x
    ∃g:SL(2,ℝ),∃hg:2 < |Matrix.trace g.val|,
      H=Subgroup.zpowers g ∧ Axial.translationLength g=(Q).model.curves.length ((Q).boundary.curve j) ∧
      ∀w:ℍ,OrbitSurface.projection H w∈frontier A→
        (Q).model.surface.project w∉nativeGraph B hc l s z hz N hN hNon→
        (WP.V5.Stage1.CylinderCompact.normalizedPoint g hg w).re=0:=by
  let C:=graphFaceRegion B hc l s z hz N hN hNon c
  let U:=J '' C
  let H:=WP.V5.Stage1.CyclicMetric.componentGroup K U x
  let W:=connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
  let beta:=(Q).boundary.curve j
  let u:=Classes.representative K beta.down
  obtain ⟨b,hgroup,hperiod,hg⟩:=actual_specified_cuff_component_generator B hc l s z hz N hN hNon C e j hj x hx
  let g:SL(2,ℝ):=((b*(deckEquiv K).symm u.deck*b⁻¹:K):SL(2,ℝ))
  have htraceC:(Q).model.curves.trace beta⊆C:=by
    rw [←hj]
    rintro p ⟨v,rfl⟩
    exact (e (v,⟨0,by simp⟩)).property
  have hU:∀r:ℝ,OrbitSurface.projection K (u.axis r)∈U:=by
    intro r
    have ht:OrbitSurface.projection K (u.axis r)∈Classes.trace K beta.down:=⟨u.axis r,mem_range_self r,rfl⟩
    rw [←actual_native_trace_full_orbit B hc l s z hz N hN hNon beta] at ht
    obtain ⟨p,hp,hpJ⟩:=ht
    exact ⟨p,htraceC hp,hpJ⟩
  refine ⟨g,hg,hgroup,hperiod,?_⟩
  intro w hw hng
  have hselected:=actual_boundary_face_frontier_selected_cuff B hc l s z hz N hN hNon c e j hj x w hw hng
  have hdomain: w∈(Q).model.surface.domain:=
    (actual_frontier_representative_native B hc l s z hz N hN hNon c x w hw).1
  have hpi:=CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon w hdomain
  have hpre:w∈OrbitSurface.projection K ⁻¹' U:=⟨(Q).model.surface.project w,htraceC hselected,hpi⟩
  have hfw:w∈frontier W:=by
    rw [←preimage_frontier H W (componentGroup_invariant K U x)]
    exact hw
  have hwW:w∈W:=closure_connectedComponentIn_inter_subset (OrbitSurface.projection K ⁻¹' U) x ⟨hfw.1,hpre⟩
  have ht:OrbitSurface.projection K w∈Classes.trace K beta.down:=by
    rw [←actual_native_trace_full_orbit B hc l s z hz N hN hNon beta]
    exact ⟨(Q).model.surface.project w,hselected,hpi⟩
  obtain ⟨v,⟨t,rfl⟩,hv⟩:=ht
  obtain ⟨a,ha⟩:=(OrbitSurface.projection_eq_iff K (u.axis t) w).mp hv
  have haxis:a • u.axis t∈W:=ha.symm ▸ hwW
  have hz:=translated_axis_in_cyclic_component_normalized_waist K U x u a g hg hgroup hU t haxis
  simpa only [ha] using hz

end WP.V5.Stage1.CylinderArea
