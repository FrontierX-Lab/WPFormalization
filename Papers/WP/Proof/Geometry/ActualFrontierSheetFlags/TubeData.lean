import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.Types

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetFlags
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.StrongTrace WP.V5.Stage1.PhysicalSides
open WP.V5.Stage1.FinitePrimitive

/-- A fixed small full box admits exact fixed-radius actual side labels.
The radius is genuinely shrunk to the two proved component rectangles. -/
theorem cube_side_components {X:Type u} [TopologicalSpace X]
    (F:ℝ×ℝ → X) (G:Set X) (t R:ℝ) (hR:0<R)
    (hF:ContinuousOn F (fullBox t R))
    (hG:∀p∈fullBox t R,F p∈G ↔ p.2=0) :
    ∃r>0,r≤R ∧ ∃labels:Bool → ConnectedComponents {p:X //p∉G},
      ∀b:Bool,∀p∈sideBox t r b,∃h:F p∉G,ConnectedComponents.mk (⟨F p,h⟩:{p:X //p∉G})=labels b:=by
  have one (b:Bool):∃c,SideAdjoins F G t b c:=by
    apply sideAdjoins_of_box F G t R hR b (hF.mono (sideBox_subset_full t R b))
    intro p hp hpg
    exact (sideBox_abs_and_nonzero t R b p hp).2.2 ((hG p (sideBox_subset_full t R b hp)).mp hpg)
  obtain ⟨c0,r0,hr0,h0⟩:=one false
  obtain ⟨c1,r1,hr1,h1⟩:=one true
  let r:=min R (min r0 r1)
  have hr:0<r:=lt_min hR (lt_min hr0 hr1)
  refine ⟨r,hr,min_le_left _ _,(fun b=>if b then c1 else c0),?_⟩
  intro b p hp
  cases b
  · exact h0 p (sideBox_shift_subset t t r r0 false
      (by simpa only [sub_self,abs_zero,zero_add] using
        ((min_le_right R (min r0 r1)).trans (min_le_left r0 r1))) hp)
  · exact h1 p (sideBox_shift_subset t t r r1 true
      (by simpa only [sub_self,abs_zero,zero_add] using
        ((min_le_right R (min r0 r1)).trans (min_le_right r0 r1))) hp)

/-- Away from the ORIGINAL finite vertices, the SAME native graph has
an actual physical tube, continuous partial projection and exact zero-line
semantics, with a fixed component on each real half-box. All this data is
constructed, not an incoming sheet-assignment or chart field. -/
theorem actual_regular_native_tube
    (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
    (l:SL2Lift (sourceDeck B.surface)) (s:Finset B.curves.Primitive)
    (z:ℍ) (hz:B.surface.project z∈carrier B s)
    [PreconnectedSpace (catalogueNetwork B hc l s).support]
    (hNon:2 ≤ s.card ∨ ∃gamma∈s,¬SimpleTrace B gamma)
    (p:(CoreAmbientCut.actualCorePiece B hc l s z hz (catalogueNetwork B hc l s)
      (catalogueNetwork_support B hc l s) hNon).model.surface.Point)
    (hp:p∈nativeGraph B hc l s z hz (catalogueNetwork B hc l s)
      (catalogueNetwork_support B hc l s) hNon)
    (hn:(CoreAmbientCut.actualCorePiece B hc l s z hz (catalogueNetwork B hc l s)
      (catalogueNetwork_support B hc l s) hNon).point p∉(catalogueNetwork B hc l s).vertices) :
    ∃ (t r:ℝ) (H:(ℝ×ℝ)≃ₜℍ)
      (labels:Bool → graphFaces B hc l s z hz (catalogueNetwork B hc l s)
        (catalogueNetwork_support B hc l s) hNon),
      0<r ∧
      (CoreAmbientCut.actualCorePiece B hc l s z hz (catalogueNetwork B hc l s)
        (catalogueNetwork_support B hc l s) hNon).model.surface.project (H (t,0))=p ∧
      (∀v∈fullBox t r,H v∈interior (CoreAmbientCut.actualCorePiece B hc l s z hz
        (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon).model.surface.domain) ∧
      ContinuousOn (fun v=>(CoreAmbientCut.actualCorePiece B hc l s z hz
        (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon).model.surface.project (H v)) (fullBox t r) ∧
      (∀v∈fullBox t r,(CoreAmbientCut.actualCorePiece B hc l s z hz
        (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon).model.surface.project (H v)∈
          nativeGraph B hc l s z hz (catalogueNetwork B hc l s)
            (catalogueNetwork_support B hc l s) hNon ↔ v.2=0) ∧
      (∀b:Bool,∀v∈sideBox t r b,∃h:(CoreAmbientCut.actualCorePiece B hc l s z hz
        (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon).model.surface.project (H v)∉
          nativeGraph B hc l s z hz (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon,
        ConnectedComponents.mk ⟨(CoreAmbientCut.actualCorePiece B hc l s z hz
          (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon).model.surface.project (H v),h⟩=labels b) :=by
  let N:=catalogueNetwork B hc l s
  let Q:=CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
  let G:=nativeGraph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
  obtain ⟨p0,hp0⟩:=hp
  have hpA:p0.val=Q.point p:=by
    have hh:=congrArg Q.point hp0
    rw [CorePI1.actualCarrierPoint_ambient] at hh
    exact hh
  obtain ⟨e,t,ht,het⟩:=mem_iUnion.mp p0.property
  have hetp:N.curve e t=Q.point p:=het.trans hpA
  have htI:t∈Ioo (N.start e) (N.finish e):=by
    constructor
    · apply lt_of_le_of_ne ht.1
      intro he
      apply hn
      rw [←hetp,←he]
      exact N.start_vertex e
    · apply lt_of_le_of_ne ht.2
      intro he
      apply hn
      rw [←hetp,he]
      exact N.finish_vertex e
  obtain ⟨a,hcurve,_hperiod,haI⟩:=catalogue_edge_native_primitive_sheet B hc l s z hz hNon e
  obtain ⟨H,hH⟩:=primitive_axis_tube_coordinates B.surface a
  have haC:=haI t ⟨htI.1.le,htI.2.le⟩
  have hproj:Q.model.surface.project (H (t,0))=p:=by
    rw [hH t]
    apply Q.interior_injective ⟨a.axis t,haC,rfl⟩
      (hp0 ▸ CorePI1.actualCarrierPoint_interior B hc l s z hz N (catalogueNetwork_support B hc l s) hNon p0)
    exact (CorePI1.actualPiecePoint_project B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon _ (interior_subset haC)).trans
        ((hcurve t).symm.trans hetp)
  obtain ⟨rho,hrho,hC,hline⟩:=regular_edge_native_line_germ B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon e a hcurve t htI haC
  obtain ⟨R,hR,hrect⟩:=tube_rectangle_inside H t (ball (a.axis t) rho) isOpen_ball
    (by rw [hH t];exact mem_ball_self hrho)
  have hB:∀v∈fullBox t R,H v∈ball (a.axis t) rho:=by
    intro v hv
    apply hrect v
    · exact abs_lt.mpr ⟨by linarith [hv.1.1],by linarith [hv.1.2]⟩
    · exact abs_lt.mpr hv.2
  let F:ℝ×ℝ → Q.model.surface.Point:=fun v=>Q.model.surface.project (H v)
  have hF:ContinuousOn F (fullBox t R):=
    (source_projection_continuousOn_domain Q.model.surface).comp H.continuous.continuousOn
      (fun v hv=>interior_subset (hC (hB v hv)))
  have hG:∀v∈fullBox t R,F v∈G ↔ v.2=0:=by
    intro v hv
    have hh:F v∈G ↔ H v∈range a.axis:=
      ⟨fun h=>(hline.subset ⟨hB v hv,h⟩).2,fun h=>(hline.symm.subset ⟨hB v hv,h⟩).2⟩
    exact hh.trans (tube_line_iff H a.axis hH v)
  obtain ⟨r,hr,hrR,labels,hlab⟩:=cube_side_components F G t R hR hF hG
  refine ⟨t,r,H,labels,hr,hproj,?_,hF.mono (fullBox_mono t r R hrR),?_,hlab⟩
  · exact fun v hv=>hC (hB v (fullBox_mono t r R hrR hv))
  · exact fun v hv=>hG v (fullBox_mono t r R hrR hv)

end WP.V5.Stage1.SheetFlags
