import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Union

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.NSSecond
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.SupportConjugation

def pairCatalogue (B:BorderedGeometry.{u,v})(T:ℝ):Finset (IntersectingPair B):=
 ((nonsimpleCatalogue B T).product (nonsimpleCatalogue B T)).subtype
  (fun p:({gamma:B.curves.Primitive//¬SimpleTrace B gamma}×{gamma:B.curves.Primitive//¬SimpleTrace B gamma})=>
   ¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val))

def intersectingPairSum (B:BorderedGeometry.{u,v})(f g:ℝ→ℝ)(T:ℝ):ℝ:=
 ∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
  if ¬Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val) then
   primitiveWeight B f T gamma.val*primitiveWeight B g T delta.val else 0

theorem mem_pairCatalogue (B:BorderedGeometry.{u,v})(T:ℝ)(p:IntersectingPair B):
 p∈pairCatalogue B T ↔p.val.1∈nonsimpleCatalogue B T∧p.val.2∈nonsimpleCatalogue B T:=by
 have hh:p∈pairCatalogue B T ↔p.val∈(nonsimpleCatalogue B T).product (nonsimpleCatalogue B T):=
  Finset.mem_subtype
 exact hh.trans Finset.mem_product

theorem intersectingPairSum_eq_pairCatalogue (B:BorderedGeometry.{u,v})(f g:ℝ→ℝ)(T:ℝ):
 intersectingPairSum B f g T=∑p∈pairCatalogue B T,
  primitiveWeight B f T p.val.1.val*primitiveWeight B g T p.val.2.val:=by
 symm
 calc
  _=∑p∈((nonsimpleCatalogue B T).product (nonsimpleCatalogue B T)).filter
    (fun p=>¬Disjoint (B.curves.trace p.1.val) (B.curves.trace p.2.val)),
    primitiveWeight B f T p.1.val*primitiveWeight B g T p.2.val:=
   Finset.sum_subtype_eq_sum_filter _
  _=_:=by
   rw [Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]
   rfl

variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
 (SP:SupportingPieceClassics B hc)(J:IntersectingPair B→CarrierImage B hc SP)
 (hJ:∀p:IntersectingPair B,∃P:SupportingPieceData B {p.val.1.val,p.val.2.val},
  P.piece.point '' intrinsicInterior P.piece.model=(J p).val ∧
  P.piece.model.surface.area univ≤ENNReal.ofReal (2*(B.curves.length p.val.1.val+B.curves.length p.val.2.val)) ∧
  boundaryLength P.piece.boundary≤2*(B.curves.length p.val.1.val+B.curves.length p.val.2.val))

include hJ in
private theorem joint_contains (p:IntersectingPair B):
 B.curves.trace p.val.1.val⊆(J p).val ∧B.curves.trace p.val.2.val⊆(J p).val:=by
 obtain ⟨P,hP,_hA,_hW⟩:=hJ p
 constructor
 · exact hP ▸ P.contains _ (by simp)
 · exact hP ▸ P.contains _ (by simp)

include hJ in
/-- The fibre cardinality is bounded by a TRUE primitive-pair injection
into ONE chosen native carrier spectrum. It never counts each record once
by replacing a weighted fibre with a pool-cardinality assertion. -/
theorem pair_fibre_card_bound (T:ℝ)(_hT:0≤T)(C:ℝ)(_hC:0<C)
 (hCount:∀(D:BorderedGeometry.{u,v})(P:IntrinsicPiece D),
   P.model.surface.area univ≤ENNReal.ofReal (4*T) →
   ∀F:Finset D.curves.Primitive,(∀gamma∈F,D.curves.length gamma≤T)→
    (∀gamma∈F,D.curves.trace gamma⊆P.point '' intrinsicInterior P.model)→(F.card:ℝ)≤C)
 (Y:CarrierImage B hc SP):
 (((pairCatalogue B T).filter (fun p=>J p=Y)).card:ℝ)≤C^2:=by
 let s:=(pairCatalogue B T).filter (fun p=>J p=Y)
 by_cases hs:s.Nonempty
 · obtain ⟨p0,hp0⟩:=hs
   obtain ⟨hp0T,hp0Y⟩:=Finset.mem_filter.mp hp0
   obtain ⟨P,hP,hA,hW⟩:=hJ p0
   have hp0s: p0.val.1∈nonsimpleCatalogue B T∧p0.val.2∈nonsimpleCatalogue B T:=
    (mem_pairCatalogue B T p0).mp hp0T
   have h0:B.curves.length p0.val.1.val≤T:=
    (B.curves.mem_short T _).mp (Finset.mem_subtype.mp hp0s.1)
   have h1:B.curves.length p0.val.2.val≤T:=
    (B.curves.mem_short T _).mp (Finset.mem_subtype.mp hp0s.2)
   have hBudget: P.piece.model.surface.area univ≤ENNReal.ofReal (4*T):=
    (intersecting_pair_budget_of_short B p0 P hA hW T h0 h1).1
   let F:=(B.curves.short T).filter (fun gamma=>B.curves.trace gamma⊆Y.val)
   have hFc:(F.card:ℝ)≤C:=by
    apply hCount B P.piece hBudget F
    · intro gamma hg
      exact (B.curves.mem_short T _).mp (Finset.mem_filter.mp hg).1
    · intro gamma hg
      rw [hP,hp0Y]
      exact (Finset.mem_filter.mp hg).2
   have hMaps:Set.MapsTo (fun p:IntersectingPair B=>(p.val.1.val,p.val.2.val))
      (s:Set (IntersectingPair B)) ((F.product F):Set (B.curves.Primitive×B.curves.Primitive)):=by
    intro p hp
    obtain ⟨hpT,hpY⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp0,hp1⟩:=(mem_pairCatalogue B T p).mp hpT
    have hContains:=joint_contains B hc SP J hJ p
    rw [hpY] at hContains
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp0,hContains.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp1,hContains.2⟩⟩
   have hInject:Set.InjOn (fun p:IntersectingPair B=>(p.val.1.val,p.val.2.val)) (s:Set (IntersectingPair B)):=by
    intro p _ q _ he
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst he)
    · exact Subtype.ext (congrArg Prod.snd he)
   have hn:s.card≤F.card*F.card:=by
    have hh:=Finset.card_le_card_of_injOn _ hMaps hInject
    rw [Finset.product_eq_sprod,Finset.card_product] at hh
    exact hh
   calc
    _≤(F.card:ℝ)^2:=by
     have hh:(s.card:ℝ)≤(F.card:ℝ)*(F.card:ℝ):=by exact_mod_cast hn
     simpa only [pow_two] using hh
    _≤C^2:=pow_le_pow_left₀ (Nat.cast_nonneg _) hFc 2
 · have he:s=∅:=Finset.not_nonempty_iff_eq_empty.mp hs
   change (s.card:ℝ)≤C^2
   simpa only [he,Finset.card_empty,Nat.cast_zero] using sq_nonneg C

include hJ in
theorem pair_card_bound (T:ℝ)(hT:0≤T)(C:ℝ)(hC:0<C)
 (hCount:∀(D:BorderedGeometry.{u,v})(P:IntrinsicPiece D),
   P.model.surface.area univ≤ENNReal.ofReal (4*T) →
   ∀F:Finset D.curves.Primitive,(∀gamma∈F,D.curves.length gamma≤T)→
    (∀gamma∈F,D.curves.trace gamma⊆P.point '' intrinsicInterior P.model)→(F.card:ℝ)≤C):
 ((pairCatalogue B T).card:ℝ)≤(((pairCatalogue B T).image J).card:ℝ)*C^2:=by
 rw [Finset.card_eq_sum_card_image J (pairCatalogue B T),Nat.cast_sum]
 calc
  _≤∑_Y∈(pairCatalogue B T).image J,C^2:=by
   apply Finset.sum_le_sum
   intro Y _
   exact pair_fibre_card_bound B hc SP J hJ T hT C hC hCount Y
  _=_:=by simp

include hJ in
/-- A REAL weighted overlap bound from bounded native pair fibres. The
intermediate hCount is the already-proved primitive producer output and
will be supplied internally by the public same-source consumer. -/
theorem intersecting_weighted_sum_bound (l:SL2Lift (sourceDeck B.surface))
 (T:ℝ)(hT:0≤T)(C:ℝ)(hC:0<C)
 (hCount:∀(D:BorderedGeometry.{u,v})(P:IntrinsicPiece D),
   P.model.surface.area univ≤ENNReal.ofReal (4*T) →
   ∀F:Finset D.curves.Primitive,(∀gamma∈F,D.curves.length gamma≤T)→
    (∀gamma∈F,D.curves.trace gamma⊆P.point '' intrinsicInterior P.model)→(F.card:ℝ)≤C)
 (f g:ℝ→ℝ)(b0 b1:ℝ)(hb0:0≤b0)(hb1:0≤b1)(hf:∀x,|f x|≤b0)(hg:∀x,|g x|≤b1):
 |intersectingPairSum B f g T|≤(C^2*(2*(⌊2*T⌋₊:ℝ))^2)*b0*b1*
   (((pairCatalogue B T).image J).card:ℝ):=by
 rw [intersectingPairSum_eq_pairCatalogue]
 have hW(p:IntersectingPair B):
  |primitiveWeight B f T p.val.1.val*primitiveWeight B g T p.val.2.val|≤
   (2*(⌊2*T⌋₊:ℝ))^2*b0*b1:=by
  rw [abs_mul]
  have h0:=nonsimple_primitive_weight_bound B hc l _ p.val.1.property f T b0 hT hb0 hf
  have h1:=nonsimple_primitive_weight_bound B hc l _ p.val.2.property g T b1 hT hb1 hg
  calc
   _≤((2*(⌊2*T⌋₊:ℝ))*b0)*((2*(⌊2*T⌋₊:ℝ))*b1):=
    mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
   _=_:=by ring
 calc
  _≤∑p∈pairCatalogue B T,|primitiveWeight B f T p.val.1.val*primitiveWeight B g T p.val.2.val|:=
   Finset.abs_sum_le_sum_abs _ _
  _≤∑_p∈pairCatalogue B T,(2*(⌊2*T⌋₊:ℝ))^2*b0*b1:=
   Finset.sum_le_sum (fun p _=>hW p)
  _=((pairCatalogue B T).card:ℝ)*((2*(⌊2*T⌋₊:ℝ))^2*b0*b1):=by simp
  _≤((((pairCatalogue B T).image J).card:ℝ)*C^2)*((2*(⌊2*T⌋₊:ℝ))^2*b0*b1):=
   mul_le_mul_of_nonneg_right (pair_card_bound B hc SP J hJ T hT C hC hCount) (by positivity)
  _=_:=by ring

end WP.V5.NSSecond
