import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.NativeGerm
import Papers.WP.Proof.Geometry.ActualDartMetric.ExistLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PhysicalSides
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.DartMetric
open WP.V5.Stage1.FinitePrimitive

theorem native_graph_lift_interior
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z∈carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma∈s,¬SimpleTrace B gamma)
    (w : ℍ) (hw : w∈(CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.domain)
    (hG : (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.project w∈
      nativeGraph B hc l s z hz N hN hNon) :
    w∈interior (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.domain := by
  let _ : DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
  let _ : IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
  let F:=CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
  let K:=FiniteCut.pieceGroup l.group F z
  let C:=FiniteCut.pieceDomain l.group F z
  have hpI:(CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.project w∈
      intrinsicInterior (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model:=by
    obtain ⟨p,hp⟩:=hG
    rw [←hp]
    exact CorePI1.actualCarrierPoint_interior B hc l s z hz N hN hNon p
  have hJ:OrbitSurface.projection K w∈interior (imageDomain K C):=by
    rw [←CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon w hw]
    change (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.project w∈
      (CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon) ⁻¹' interior (imageDomain K C)
    rw [RNRegion.actualFullOrbitMap_preimage_interior B hc l s z hz N hN hNon]
    exact hpI
  have hwI:w∈interior C:=by
    rw [←preimage_interior K C (FiniteCut.pieceDomain_invariant l.group F z)]
    exact hJ
  rw [actual_native_domain B hc l s z hz N hN hNon]
  exact hwI

/-- Every original catalogue edge has ONE genuine physical primitive lift
whose ENTIRE closed edge lies inside its OWN native core INTERIOR. Both
local sides there are consequently available; this is derived for this
actual core, and is not asserted for an arbitrary partial domain. -/
theorem catalogue_edge_native_primitive_sheet
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z∈carrier B s)
    [PreconnectedSpace (catalogueNetwork B hc l s).support]
    (hNon : 2 ≤ s.card ∨ ∃ gamma∈s,¬SimpleTrace B gamma)
    (e : (catalogueNetwork B hc l s).Edge) :
    ∃ a : PrimitiveAxis B.surface.Γ B.surface.domain,
      (∀ t,(catalogueNetwork B hc l s).curve e t=B.surface.project (a.axis t)) ∧
      a.period=B.curves.length (catalogueTuple B s e.1) ∧
      ∀ t∈Icc ((catalogueNetwork B hc l s).start e) ((catalogueNetwork B hc l s).finish e),
        a.axis t∈interior (CoreAmbientCut.actualCorePiece B hc l s z hz
          (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon).model.surface.domain := by
  let N:=catalogueNetwork B hc l s
  let Q:=CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
  obtain ⟨x0,hx0,hxp⟩:=Q.model.surface.surjective_on_domain
    (nativeGraphDart B hc l s z hz N (catalogueNetwork_support B hc l s) hNon (e,false) 0)
  obtain ⟨g,b,_hg0,hg,hgb,_hperiod,_hflux⟩:=exists_pointed_native_catalogue_dart_metric
    B hc l s z hz hNon (e,false) 0 x0 hx0 hxp
  let a:=sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b
  refine ⟨a,?_,rfl,?_⟩
  · intro t
    have hm (x : ℍ):x∈B.surface.domain:=by rw [hc];trivial
    have hb:B.surface.project (b.val ((cataloguePrimitive B hc l s e).axis t))=
      B.surface.project ((cataloguePrimitive B hc l s e).axis t):=by
      apply (B.surface.fibers _ (hm _) _ (hm _)).mpr
      refine ⟨b⁻¹,?_⟩
      exact b.val.symm_apply_apply _
    exact (familyPrimitive_curve B hc l (catalogueTuple B s) (catalogueTuple_injective B s) e t).trans hb.symm
  · intro t ht
    have hd:0<N.finish e-N.start e:=sub_pos.mpr (N.interval_pos e)
    let u:unitInterval:=⟨(t-N.start e)/(N.finish e-N.start e),
      div_nonneg (sub_nonneg.mpr ht.1) hd.le,(div_le_one hd).mpr (sub_le_sub_right ht.2 _)⟩
    have hpar:N.start e+(N.finish e-N.start e)*(u:ℝ)=t:=by
      dsimp [u]
      field_simp
      ring
    have hu:g u=a.axis t:=by
      have hh:=hgb u
      change g u=a.axis (N.start e+(N.finish e-N.start e)*(u:ℝ)) at hh
      rwa [hpar] at hh
    rw [←hu]
    apply native_graph_lift_interior B hc l s z hz N (catalogueNetwork_support B hc l s) hNon (g u) (hg u).1
    rw [(hg u).2]
    exact ⟨⟨dartPoint N ((e,false),u),dartPoint_mem_support N _⟩,rfl⟩

end WP.V5.Stage1.PhysicalSides
