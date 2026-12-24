import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Bounds
import Papers.WP.Proof.Local.ConnectedCarrier.Image
import Papers.WP.Proof.Local.JointAreaSource.ActualArea
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Perimeter

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.NSSecond
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.SupportConjugation WP.V5.Stage1.FinitePrimitive

/-- Original ordered NS pairs with genuinely intersecting physical traces.
Coincident classes/images are deliberately included. -/
def IntersectingPair (B:BorderedGeometry.{u,v}):=
 {p:({gamma:B.curves.Primitive//¬SimpleTrace B gamma}×
     {gamma:B.curves.Primitive//¬SimpleTrace B gamma})//
   ¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val)}

private theorem pair_carrier_preconnected (B:BorderedGeometry.{u,v})(p:IntersectingPair B):
 IsPreconnected (carrier B {p.val.1.val,p.val.2.val}):=by
 have he:carrier B {p.val.1.val,p.val.2.val}=
  B.curves.trace p.val.1.val∪B.curves.trace p.val.2.val:=by simp [carrier]
 rw [he]
 exact IsPreconnected.union' (Set.not_disjoint_iff_nonempty_inter.mp p.property)
  (WP.Critical.ShortConfiguration.primitive_trace_preconnected B p.val.1.val)
  (WP.Critical.ShortConfiguration.primitive_trace_preconnected B p.val.2.val)

private theorem pair_period_sum_le (B:BorderedGeometry.{u,v})(p:IntersectingPair B):
 (∑gamma∈({p.val.1.val,p.val.2.val}:Finset B.curves.Primitive),B.curves.length gamma)≤
 B.curves.length p.val.1.val+B.curves.length p.val.2.val:=by
 by_cases he:p.val.1.val=p.val.2.val
 · rw [he]
   simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton]
   have hl:0<B.curves.length p.val.2.val:=(B.curves.representative p.val.2.val).period_pos
   linarith
 · simp only [Finset.sum_pair he,le_refl]

/-- The actual UNBASED two-geodesic graph produces ONE genuine original
carrier assignment before all cutoffs/tests. W2 bounds BOTH its real area
and whole formal perimeter; same-image membership in CarrierImage is proved. -/
theorem exists_intersecting_pair_carriers (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
 (l:SL2Lift (sourceDeck B.surface)):
 ∃(SP:SupportingPieceClassics B hc)(J:IntersectingPair B→CarrierImage B hc SP),
 ∀p:IntersectingPair B,∃P:SupportingPieceData B {p.val.1.val,p.val.2.val},
  P.piece.point '' intrinsicInterior P.piece.model=(J p).val ∧
  P.piece.model.surface.area univ≤ENNReal.ofReal (2*(B.curves.length p.val.1.val+B.curves.length p.val.2.val)) ∧
  boundaryLength P.piece.boundary≤2*(B.curves.length p.val.1.val+B.curves.length p.val.2.val):=by
 let SP:=originalSupportingPieces B hc l
 have hn(p:IntersectingPair B):({p.val.1.val,p.val.2.val}:Finset B.curves.Primitive).Nonempty:=
  ⟨p.val.1.val,by simp⟩
 have hNon(p:IntersectingPair B):
  2≤({p.val.1.val,p.val.2.val}:Finset B.curves.Primitive).card ∨
  ∃gamma∈({p.val.1.val,p.val.2.val}:Finset B.curves.Primitive),¬SimpleTrace B gamma:=
  Or.inr ⟨p.val.1.val,by simp,p.val.1.property⟩
 let P(p:IntersectingPair B):SupportingPieceData B {p.val.1.val,p.val.2.val}:=
  SP.support _ (hn p) (pair_carrier_preconnected B p) (hNon p)
 let J(p:IntersectingPair B):CarrierImage B hc SP:=⟨(P p).piece.point '' intrinsicInterior (P p).piece.model,
  WP.V5.Stage1.ConnectedCarrier.supporting_piece_image_mem_allFilledImages B hc SP _ (hn p)
   (pair_carrier_preconnected B p) (hNon p) (P p)⟩
 refine ⟨SP,J,?_⟩
 intro p
 refine ⟨P p,rfl,?_,?_⟩
 · let F:Finset B.curves.Primitive:={p.val.1.val,p.val.2.val}
   let z:=catalogueBasepoint B F (hn p)
   have hz:B.surface.project z∈carrier B F:=catalogueBasepoint_mem B F (hn p)
   let :PreconnectedSpace (catalogueNetwork B hc l F).support:=
    catalogueNetwork_preconnected B hc l F (pair_carrier_preconnected B p)
   have hA:=WP.V5.Stage1.JointAreaSource.actual_catalogue_area_le_twice_original_periods
    B hc l F z hz (hNon p)
   change (P p).piece.model.surface.area univ≤_ at hA
   calc
    _≤2*ENNReal.ofReal (∑gamma∈F,B.curves.length gamma):=hA
    _=ENNReal.ofReal (2*(∑gamma∈F,B.curves.length gamma)):=by rw [ENNReal.ofReal_mul (by norm_num)];norm_num
    _≤_:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pair_period_sum_le B p) (by norm_num))
 · exact (originalSupportingPieces_boundaryLength_le B hc l _ (hn p)
    (pair_carrier_preconnected B p) (hNon p)).trans
      (mul_le_mul_of_nonneg_left (pair_period_sum_le B p) (by norm_num))

/-- The paper's fixed support gives the real 4T/4T budget, not an own
input bound or an inference from perimeter to area. -/
theorem intersecting_pair_budget_of_short (B:BorderedGeometry.{u,v})
 (p:IntersectingPair B)(P:SupportingPieceData B {p.val.1.val,p.val.2.val})
 (hArea:P.piece.model.surface.area univ≤ENNReal.ofReal (2*(B.curves.length p.val.1.val+B.curves.length p.val.2.val)))
 (hPer:boundaryLength P.piece.boundary≤2*(B.curves.length p.val.1.val+B.curves.length p.val.2.val))
 (T:ℝ)(h0:B.curves.length p.val.1.val≤T)(h1:B.curves.length p.val.2.val≤T):
 P.piece.model.surface.area univ≤ENNReal.ofReal (4*T) ∧boundaryLength P.piece.boundary≤4*T:=by
 constructor
 · exact hArea.trans (ENNReal.ofReal_le_ofReal (by linarith))
 · linarith

end WP.V5.NSSecond
