import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.Coordinates
import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.SideLabels
import Papers.WP.Proof.Geometry.ActualNativeFaces.Types
import Mathlib.Data.Set.Card

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PhysicalSides
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.FinitePrimitive
open WP.V5.Stage1.NativeFaces

/-- Exact scalar description of the two genuine open rectangle sides. -/
theorem sideBox_abs_and_nonzero (t r:ℝ) (b:Bool) (p:ℝ×ℝ) (hp:p∈sideBox t r b) :
    |p.1-t|<r ∧ |p.2|<r ∧ p.2≠0:=by
  have ht0:|p.1-t|<r:=abs_lt.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  have hr:0<r:=(abs_nonneg _).trans_lt ht0
  refine ⟨ht0,?_,?_⟩ <;> cases b <;> dsimp [sideBox] at hp
  · exact abs_lt.mpr ⟨hp.2.1,by linarith [hp.2.2]⟩
  · exact abs_lt.mpr ⟨by linarith [hp.2.1],hp.2.2⟩
  · exact ne_of_lt hp.2.2
  · exact ne_of_gt hp.2.1

/-- The two actual side labels cover ALL points of a smaller punctured
coordinate rectangle. This is a local complement-cover statement; it does
not count different global cover sheets over a boundary point. -/
theorem two_side_labels_cover_local {X:Type u} [TopologicalSpace X]
    (F:ℝ×ℝ → X) (G:Set X) (t:ℝ)
    (L:Bool → ConnectedComponents {x:X //x∉G})
    (hl:∀b,SideAdjoins F G t b (L b)) :
    ∃r>0,∀p:ℝ×ℝ,|p.1-t|<r → |p.2|<r → p.2≠0 →
      ∃b:Bool,∃h:F p∉G,ConnectedComponents.mk (⟨F p,h⟩:{x:X //x∉G})=L b:=by
  obtain ⟨r0,hr0,h0⟩:=hl false
  obtain ⟨r1,hr1,h1⟩:=hl true
  let r:=min r0 r1
  refine ⟨r,lt_min hr0 hr1,fun p hp1 hp2 hn=>?_⟩
  have hpI:p.1∈Ioo (t-r) (t+r):=by
    obtain ⟨hlo,hhi⟩:=abs_lt.mp hp1
    constructor <;> linarith
  by_cases hpos:0<p.2
  · have hp:p∈sideBox t r true:=⟨hpI,hpos,(abs_lt.mp hp2).2⟩
    obtain ⟨h,hc⟩:=h1 p (sideBox_shift_subset t t r r1 true
      (by simpa only [sub_self,abs_zero,zero_add] using (show r≤r1 from min_le_right r0 r1)) hp)
    exact ⟨true,h,hc⟩
  · have hneg:p.2<0:=lt_of_le_of_ne (le_of_not_gt hpos) hn
    have hp:p∈sideBox t r false:=⟨hpI,(abs_lt.mp hp2).1,hneg⟩
    obtain ⟨h,hc⟩:=h0 p (sideBox_shift_subset t t r r0 false
      (by simpa only [sub_self,abs_zero,zero_add] using (show r≤r0 from min_le_left r0 r1)) hp)
    exact ⟨false,h,hc⟩

/-- For every original physical edge, its two real geometric side flags
have unique ACTUAL native complementary components, constant along the
ENTIRE original open edge. The same axis, period and native core are
constructed internally. Two flags are retained even if their face labels
coincide. This is not a claim about arbitrary RN collar parameters. -/
theorem actual_edge_two_physical_side_labels
    (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
    (l:SL2Lift (sourceDeck B.surface)) (s:Finset B.curves.Primitive)
    (z:ℍ) (hz:B.surface.project z∈carrier B s)
    [PreconnectedSpace (catalogueNetwork B hc l s).support]
    (hNon:2 ≤ s.card ∨ ∃ gamma∈s,¬SimpleTrace B gamma)
    (e:(catalogueNetwork B hc l s).Edge) :
    ∃ (a:PrimitiveAxis B.surface.Γ B.surface.domain) (H:(ℝ×ℝ)≃ₜℍ)
      (labels:Bool → graphFaces B hc l s z hz (catalogueNetwork B hc l s)
        (catalogueNetwork_support B hc l s) hNon),
      (∀t,(catalogueNetwork B hc l s).curve e t=B.surface.project (a.axis t)) ∧
      a.period=B.curves.length (catalogueTuple B s e.1) ∧
      (∀t,H (t,0)=a.axis t) ∧
      (∀t∈Ioo ((catalogueNetwork B hc l s).start e) ((catalogueNetwork B hc l s).finish e),
        ∀b:Bool,SideAdjoins
          (fun p=>(CoreAmbientCut.actualCorePiece B hc l s z hz (catalogueNetwork B hc l s)
            (catalogueNetwork_support B hc l s) hNon).model.surface.project (H p))
          (nativeGraph B hc l s z hz (catalogueNetwork B hc l s)
            (catalogueNetwork_support B hc l s) hNon) t b (labels b)) ∧
      (∀t∈Ioo ((catalogueNetwork B hc l s).start e) ((catalogueNetwork B hc l s).finish e),
        ∀b:Bool,∀c,SideAdjoins
          (fun p=>(CoreAmbientCut.actualCorePiece B hc l s z hz (catalogueNetwork B hc l s)
            (catalogueNetwork_support B hc l s) hNon).model.surface.project (H p))
          (nativeGraph B hc l s z hz (catalogueNetwork B hc l s)
            (catalogueNetwork_support B hc l s) hNon) t b c  →  c=labels b) ∧ (range labels).Finite ∧ (range labels).ncard ≤ 2 := by
  let N:=catalogueNetwork B hc l s
  let Q:=CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
  let G:=nativeGraph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
  obtain ⟨a,hcurve,hperiod,haI⟩:=catalogue_edge_native_primitive_sheet B hc l s z hz hNon e
  obtain ⟨H,hH⟩:=primitive_axis_tube_coordinates B.surface a
  let F:ℝ×ℝ → Q.model.surface.Point:=fun p=>Q.model.surface.project (H p)
  let I:=Ioo (N.start e) (N.finish e)
  have hex:∀t∈I,∀b:Bool,∃!c:ConnectedComponents {p:Q.model.surface.Point //p∉G},
      SideAdjoins F G t b c:=by
    intro t ht b
    obtain ⟨rho,hrho,hC,hgerm⟩:=regular_edge_native_line_germ B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon e a hcurve t ht (haI t ⟨ht.1.le,ht.2.le⟩)
    obtain ⟨r,hr,hrect⟩:=tube_rectangle_inside H t (ball (a.axis t) rho) isOpen_ball
      (by rw [hH t];exact mem_ball_self hrho)
    have hb:∀p∈sideBox t r b,H p∈ball (a.axis t) rho:=by
      intro p hp
      obtain ⟨hp1,hp2,_hn⟩:=sideBox_abs_and_nonzero t r b p hp
      exact hrect p hp1 hp2
    have hF:ContinuousOn F (sideBox t r b):=
      (source_projection_continuousOn_domain Q.model.surface).comp H.continuous.continuousOn
        (fun p hp=>interior_subset (hC (hb p hp)))
    have hG:∀p∈sideBox t r b,F p∉G:=by
      intro p hp hpg
      have hline:H p∈range a.axis:=(hgerm.subset ⟨hb p hp,hpg⟩).2
      exact (sideBox_abs_and_nonzero t r b p hp).2.2 ((tube_line_iff H a.axis hH p).mp hline)
    obtain ⟨c,hc⟩:=sideAdjoins_of_box F G t r hr b hF hG
    exact ⟨c,hc,fun d hd=>sideAdjoins_unique F G t b d c hd hc⟩
  let t0:I:=⟨(N.start e+N.finish e)/2,by constructor <;> linarith [N.interval_pos e]⟩
  obtain ⟨labels,hl,hu⟩:=two_side_component_labels F G I isPreconnected_Ioo hex t0
  refine ⟨a,H,labels,hcurve,hperiod,hH,?_,?_,finite_range labels,?_⟩
  · intro t ht b
    exact hl ⟨t,ht⟩ b
  · intro t ht b c hc
    exact hu ⟨t,ht⟩ b c hc
  · simpa only [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_bool] using
      (Set.ncard_image_le (s:=(univ:Set Bool)) (f:=labels))

end WP.V5.Stage1.PhysicalSides
