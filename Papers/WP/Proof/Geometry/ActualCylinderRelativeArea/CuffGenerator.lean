import Papers.WP.Proof.Geometry.ActualCylinderCompact.SelectedWaist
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

/-- The actual component-group generator is tied to the SPECIFIED original
zero-circle slot. Its slot is identified by a real trace point in C and
native slot disjointness, not by a numeric type or an arbitrary model. -/
theorem actual_specified_cuff_component_generator
    (C:Set (Q).model.surface.Point) (e:(LoopCircle × Ici (0:ℝ))≃ₜC)
    (j:Fin (Q).model.boundaries)
    (hj:range (fun v:LoopCircle=>(e (v,⟨0,by simp⟩)).val)=
      (Q).model.curves.trace ((Q).boundary.curve j))
    (x:ℍ) (hx:OrbitSurface.projection K x∈J '' C):
    let beta:=(Q).boundary.curve j
    let u:=Classes.representative K beta.down
    let delta:=(deckEquiv K).symm u.deck
    ∃b:K,
      let g:=((b*delta*b⁻¹:K):SL(2,ℝ))
      componentGroup K (J '' C) x=Subgroup.zpowers g ∧
      Axial.translationLength g=(Q).model.curves.length beta ∧
      2 < |Matrix.trace g.val|:=by
  obtain ⟨j',b,hb,_hst,hgroup,hperiod,hhyper⟩:=
    actual_boundary_full_cover_all_components B hc l s z hz N hN hNon C ⟨j,e,hj⟩ x hx
  let beta':=(Q).boundary.curve j'
  let u':=Classes.representative K beta'.down
  let U:=J '' C
  have hu0:OrbitSurface.projection K (u'.axis 0)∈U:=by
    by_contra hn
    have hem:connectedComponentIn (OrbitSurface.projection K ⁻¹' U) (u'.axis 0)=∅:=
      connectedComponentIn_eq_empty hn
    have hxx:x∈connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x:=mem_connectedComponentIn hx
    rw [←hb] at hxx
    change x∈b • connectedComponentIn (OrbitSurface.projection K ⁻¹' U) (u'.axis 0) at hxx
    rw [hem] at hxx
    simp only [smul_set_empty,mem_empty_iff_false] at hxx
  have htrace:OrbitSurface.projection K (u'.axis 0)∈Classes.trace K beta'.down:=
    ⟨u'.axis 0,mem_range_self 0,rfl⟩
  rw [←actual_native_trace_full_orbit B hc l s z hz N hN hNon beta'] at htrace
  obtain ⟨p,hp,hpJ⟩:=htrace
  obtain ⟨q,hq,hqJ⟩:=hu0
  have he:p=q:=(actual_full_orbit_isometry B hc l s z hz N hN hNon).injective (hpJ.trans hqJ.symm)
  have hpC:p∈C:=he.symm ▸ hq
  have hjj:j'=j:=actual_boundary_cylinder_slot_unique B hc l s z hz N hN hNon C e j hj j' ⟨p,hpC⟩ hp
  subst j'
  exact ⟨b,hgroup,hperiod,hhyper⟩

end WP.V5.Stage1.CylinderArea
