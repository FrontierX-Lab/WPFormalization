import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.SpineCollars
import Papers.WP.Proof.Topology.PlanarPolarCylinder

/-! The ordinary ribbon model is the image of a compact cylinder with
exactly its zero-level fibres collapsed by the actual boundary walk.
The quotient and all positive levels are computed from that map. -/

noncomputable section
set_option autoImplicit false

open Set Function Topology
open scoped unitInterval
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X)
  (R : NetworkRotation N)

/-- The original boundary walk hits every edge point, even when the two
ends of an edge coincide in the original surface. -/
theorem range_boundaryWalk_eq_support : range (boundaryWalk N R) = N.support := by
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    exact boundaryWalk_mem_support N R p
  · intro x hx
    obtain ⟨e,s,hs,rfl⟩ := mem_iUnion.mp hx
    have hlen := sub_pos.mpr (N.interval_pos e)
    let t : I := ⟨(s - N.start e) / (N.finish e - N.start e),
      ⟨div_nonneg (sub_nonneg.mpr hs.1) hlen.le,
        (div_le_one hlen).mpr (sub_le_sub_right hs.2 _)⟩⟩
    refine ⟨Quot.mk (boundaryWalkRelation N R) ((e,false),t),?_⟩
    change N.curve e (dartParameter N (e,false) t) = N.curve e s
    congr 1
    have ht : (t : ℝ) * (N.finish e - N.start e) = s - N.start e :=
      div_mul_cancel₀ _ hlen.ne'
    simp only [dartParameter, Bool.false_eq_true, ite_false]
    linarith only [ht]

/-- The literal boundary-walk quotient is compact because there are finitely
many original dart intervals. -/
theorem compact_boundaryWalkSpace : CompactSpace (BoundaryWalkSpace N R) := by
  have hj : Surjective (Quot.mk (boundaryWalkRelation N R)) := Quot.mk_surjective
  refine ⟨?_⟩
  change IsCompact (univ : Set (Quot (boundaryWalkRelation N R)))
  rw [← range_eq_univ.mpr hj]
  exact isCompact_range continuous_quot_mk

variable (f : C(BoundaryWalkSpace N R × I, X))
  (hZero : ∀ p, f (p, 0) = boundaryWalk N R p)
  (hAway : ∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → f p ∉ N.support)

include hZero in
private theorem ribbon_floor_eq (p : BoundaryWalkSpace N R × I) (hp : p.2 = 0) :
    f p = boundaryWalk N R p.1 := by
  have he : p = (p.1, 0) := Prod.ext rfl hp
  exact (congrArg f he).trans (hZero p.1)

include hZero hAway in
/-- At a positive radial time the embedding retains the entire walk coordinate.
The inverse is continuous on the actual range by the compact quotient, where
the zero-fibre identifications have been removed by an open restriction. -/
def ribbonPositiveHomeomorph
    (hInj : InjOn f {p | 0 < p.2.val}) :
    {p : BoundaryWalkSpace N R × I // 0 < p.2.val} ≃ₜ
      {x : range f // x.val ∉ N.support} := by
  letI := compact_boundaryWalkSpace N R
  let q : (BoundaryWalkSpace N R × I) → range f := rangeFactorization f
  have hqC : Continuous q := f.continuous.subtype_mk _
  have hq : IsQuotientMap q :=
    IsQuotientMap.of_surjective_continuous (rangeFactorization_surjective (f := f)) hqC
  let O : Set (range f) := {x | x.val ∉ N.support}
  have hO : IsOpen O := N.support_compact.isClosed.isOpen_compl.preimage
    continuous_subtype_val
  have hpos (p : BoundaryWalkSpace N R × I) : p ∈ q ⁻¹' O ↔ 0 < p.2.val := by
    change f p ∉ N.support ↔ 0 < p.2.val
    constructor
    · intro hp
      by_contra! ht
      have hz : p.2 = 0 := Subtype.ext (le_antisymm ht p.2.property.1)
      exact hp ((ribbon_floor_eq N R f hZero p hz).symm ▸ boundaryWalk_mem_support N R p.1)
    · exact hAway p
  let S : {p : BoundaryWalkSpace N R × I // 0 < p.2.val} ≃ₜ (q ⁻¹' O) :=
    Homeomorph.setCongr (Set.ext fun p => (hpos p).symm)
  have hqr := hq.restrictPreimage_isOpen hO
  have hqrInj : Injective (O.restrictPreimage q) := by
    intro x y hxy
    apply Subtype.ext
    exact hInj ((hpos x.val).mp x.property) ((hpos y.val).mp y.property)
      (congrArg (fun z : O => z.val.val) hxy)
  let E := Equiv.ofBijective (O.restrictPreimage q) ⟨hqrInj,hqr.surjective⟩
  have hInv : Continuous E.symm := by
    apply hqr.continuous_iff.mpr
    change Continuous (E.symm ∘ E)
    convert continuous_id using 1
    exact funext E.symm_apply_apply
  exact S.trans ⟨E,hqr.continuous,hInv⟩

private def descendRibbonMap {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {q : A → B} (hq : IsQuotientMap q)
    (g : C(A, C)) (h : ∀ x y, q x = q y → g x = g y) : C(B,C) where
  toFun y := g (surjInv hq.surjective y)
  continuous_toFun := by
    apply hq.continuous_iff.mpr
    have heq : (fun y => g (surjInv hq.surjective y)) ∘ q = g :=
      funext fun x => h _ _ (surjInv_eq hq.surjective (q x))
    rw [heq]
    exact g.continuous

@[simp] private theorem descendRibbonMap_apply {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {q : A → B} (hq : IsQuotientMap q)
    (g : ContinuousMap A C) (h : ∀ x y, q x = q y → g x = g y) (x : A) :
    descendRibbonMap hq g h (q x) = g x :=
  h _ _ (surjInv_eq hq.surjective (q x))

include hZero hAway in
private theorem ribbon_zero_fibre (hInj : InjOn f {p | 0 < p.2.val})
    {p p' : BoundaryWalkSpace N R × I} (he : f p = f p') :
    p = p' ∨ (p.2 = 0 ∧ p'.2 = 0) := by
  have hPos (z : BoundaryWalkSpace N R × I) : 0 < z.2.val ↔ f z ∉ N.support := by
    refine ⟨hAway z,?_⟩
    intro h
    by_contra! ht
    have hz : z.2 = 0 := Subtype.ext (le_antisymm ht z.2.property.1)
    exact h ((ribbon_floor_eq N R f hZero z hz).symm ▸ boundaryWalk_mem_support N R z.1)
  by_cases hp : 0 < p.2.val
  · exact Or.inl (hInj hp ((hPos p').mpr (he ▸ (hPos p).mp hp)) he)
  · have hp' : ¬ 0 < p'.2.val := fun hp' => hp ((hPos p).mpr (he.symm ▸ (hPos p').mp hp'))
    exact Or.inr ⟨Subtype.ext (le_antisymm (not_lt.mp hp) p.2.property.1),
      Subtype.ext (le_antisymm (not_lt.mp hp') p'.2.property.1)⟩

include hZero hAway in
/-- Shrinking the radial coordinate descends through precisely the original
zero-fibre identifications, fixes the spine, and ends at the boundary walk. -/
theorem ribbon_relative_deformation (hInj : InjOn f {p | 0 < p.2.val})
    (hS : N.support ⊆ range f) :
    ∃ r : ContinuousMap (range f) N.support,
      Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id (range f))
        ((setInclusion hS).comp r) {x : range f | x.val ∈ N.support}) ∧
      ∀ p, r (rangeFactorization f (p,1)) = walkInSupport N R p := by
  letI := compact_boundaryWalkSpace N R
  let q : (BoundaryWalkSpace N R × I) → range f := rangeFactorization f
  have hc : Continuous q := f.continuous.subtype_mk _
  have hq := IsQuotientMap.of_surjective_continuous (rangeFactorization_surjective (f := f)) hc
  let r₀ : C(BoundaryWalkSpace N R × I,N.support) :=
    ⟨fun p => walkInSupport N R p.1,(walkInSupport N R).continuous.comp continuous_fst⟩
  have hR (p p' : BoundaryWalkSpace N R × I) (he : q p = q p') : r₀ p = r₀ p' := by
    have he' : f p = f p' := congrArg Subtype.val he
    rcases ribbon_zero_fibre N R f hZero hAway hInj he' with hp | ⟨hp,hp'⟩
    · exact congrArg r₀ hp
    · apply Subtype.ext
      exact (ribbon_floor_eq N R f hZero p hp).symm.trans
        (he'.trans (ribbon_floor_eq N R f hZero p' hp'))
  let r := descendRibbonMap hq r₀ hR
  have hr (p : BoundaryWalkSpace N R × I) : r (q p) = walkInSupport N R p.1 :=
    descendRibbonMap_apply hq r₀ hR p
  let Q : (I × (BoundaryWalkSpace N R × I)) → I × range f := fun z => (z.1,q z.2)
  have hQ : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous
    (fun z => by obtain ⟨p,hp⟩ := hq.surjective z.2; exact ⟨(z.1,p),Prod.ext rfl hp⟩)
    (continuous_fst.prodMk (hc.comp continuous_snd))
  let s : (I × (BoundaryWalkSpace N R × I)) → BoundaryWalkSpace N R × I :=
    fun z => (z.2.1,unitInterval.symm z.1 * z.2.2)
  have hs : Continuous s := (continuous_fst.comp continuous_snd).prodMk
    ((unitInterval.continuous_symm.comp continuous_fst).mul
      (continuous_snd.comp continuous_snd))
  let d₀ : C(I × (BoundaryWalkSpace N R × I),range f) := ⟨q ∘ s,hc.comp hs⟩
  have hD (z z' : I × (BoundaryWalkSpace N R × I)) (he : Q z = Q z') : d₀ z = d₀ z' := by
    have heTime : z.1 = z'.1 := congrArg (fun x : I × range f => x.1) he
    have hePoint : f z.2 = f z'.2 := congrArg (fun x : I × range f => x.2.val) he
    rcases ribbon_zero_fibre N R f hZero hAway hInj hePoint with hp | ⟨hp,hp'⟩
    · exact congrArg d₀ (Prod.ext heTime hp)
    · apply Subtype.ext
      change f (z.2.1,unitInterval.symm z.1 * z.2.2) =
        f (z'.2.1,unitInterval.symm z'.1 * z'.2.2)
      simp only [hp,hp',mul_zero]
      change f (z.2.1,z.2.2) = f (z'.2.1,z'.2.2) at hePoint
      simpa only [hp,hp'] using hePoint
  let d := descendRibbonMap hQ d₀ hD
  have hd (t : I) (p : BoundaryWalkSpace N R × I) :
      d (t,q p) = q (p.1,unitInterval.symm t * p.2) :=
    descendRibbonMap_apply hQ d₀ hD (t,p)
  refine ⟨r, ⟨{
    toHomotopy := {
      toContinuousMap := d
      map_zero_left := ?_
      map_one_left := ?_ }
    prop' := ?_ }⟩, ?_⟩
  · intro x
    obtain ⟨p,rfl⟩ := hq.surjective x
    change d (0,q p) = q p
    rw [hd,unitInterval.symm_zero,one_mul]
  · intro x
    obtain ⟨p,rfl⟩ := hq.surjective x
    apply Subtype.ext
    change (d (1,q p)).val = (r (q p)).val
    rw [hd,hr,unitInterval.symm_one,zero_mul]
    exact hZero p.1
  · intro t x hx
    obtain ⟨p,rfl⟩ := hq.surjective x
    change f p ∈ N.support at hx
    have hp : p.2 = 0 := by
      by_contra hn
      exact hAway p (lt_of_le_of_ne p.2.property.1 (Ne.symm (Subtype.val_injective.ne hn))) hx
    change d (t,q p) = q p
    rw [hd,hp,mul_zero]
    exact congrArg q (Prod.ext rfl hp.symm)
  · intro p
    exact hr (p,1)

private def positiveRibbonRadius (W : Type*) [TopologicalSpace W] :
    (W × Ici (0 : ℝ)) ≃ₜ {p : W × I // 0 < p.2.val} := by
  let H := WP.Topology.PlanarPolarCylinder.cylinderRadius
  let j (t : Ici (0 : ℝ)) : I :=
    ⟨(H t).val,⟨(H t).property.1.le,(H t).property.2⟩⟩
  let k (t : {p : W × I // 0 < p.2.val}) : Ioc (0 : ℝ) 1 :=
    ⟨t.val.2.val,⟨t.property,t.val.2.property.2⟩⟩
  have hj : Continuous j := (continuous_subtype_val.comp H.continuous).subtype_mk _
  have hk : Continuous k :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  exact {
    toFun := fun z => ⟨(z.1,j z.2),(H z.2).property.1⟩
    invFun := fun z => (z.val.1,H.symm (k z))
    left_inv := fun z => Prod.ext rfl (H.symm_apply_apply z.2)
    right_inv := by
      intro z
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      apply Subtype.ext
      change (H (H.symm (k z))).val = (k z).val
      exact congrArg (fun p : Ioc (0 : ℝ) 1 => p.val) (H.apply_symm_apply (k z))
    continuous_toFun := (continuous_fst.prodMk (hj.comp continuous_snd)).subtype_mk _
    continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
      (H.symm.continuous.comp hk) }

private theorem positiveRibbonRadius_zero (W : Type*) [TopologicalSpace W] (p : W) :
    (positiveRibbonRadius W (p,⟨0,by simp⟩)).val = (p,1) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change 1 / (1 + (0 : ℝ)) = 1
  norm_num

open WP.V5.Stage1.SupportRelativeCandidate
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups

/-- A marked boundary point keeps its original boundary walk and the same
ribbon value under the neighborhood's realized boundary homeomorphism. -/
def MarkedRibbonFrontierAt {X : Type u} [MetricSpace X] {N : EmbeddedNetwork.{u,v} X}
    (D : NeighborhoodData N) (R : NetworkRotation N) (f : BoundaryWalkSpace N R → X) : Prop :=
  ∃ h : D.rotation = R, ∀ p : BoundaryWalkSpace N R,
    (D.boundaryHomeo (h.symm ▸ p)).val.val = f p

/-- A compact embedded ribbon supplies every field of the original collared
regular neighborhood at once. Both its frontier and the zero-collar marking
use the literal actual boundary-walk coordinate of that ribbon. -/
theorem collared_neighborhood_of_ribbon_with_marking {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (f : C(BoundaryWalkSpace N R × I, OrbitSurface Γ))
    (hZero : ∀ p, f (p, 0) = boundaryWalk N R p)
    (hAway : ∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → f p ∉ N.support)
    (hInj : InjOn f {p | 0 < p.2.val})
    (hInterior : interior (range f) = f '' {p | p.2.val < 1})
    (hClosed : closure (interior (range f)) = range f) :
    ∃ D : NeighborhoodData N, D.region = range f ∧ NeighborhoodSpineCollars D ∧
      MarkedRibbonFrontierAt D R (fun p => f (p,1)) := by
  letI := compact_boundaryWalkSpace N R
  let K := range f
  have hK : IsCompact K := isCompact_range f.continuous
  have hS : N.support ⊆ interior K := by
    intro x hx
    rw [←range_boundaryWalk_eq_support N R] at hx
    obtain ⟨p,rfl⟩ := hx
    rw [hInterior]
    exact ⟨(p,0),by norm_num,(hZero p)⟩
  have hFront (p : BoundaryWalkSpace N R) : f (p,1) ∈ frontier K := by
    rw [frontier, hK.isClosed.closure_eq]
    refine ⟨mem_range_self _,?_⟩
    rw [hInterior]
    rintro ⟨q,hq,he⟩
    have h := ribbon_zero_fibre N R f hZero hAway hInj he
    rcases h with rfl | ⟨_,h⟩
    · exact (lt_irrefl (1 : ℝ)) hq
    · exact one_ne_zero h
  let b : BoundaryWalkSpace N R → {x : K // x.val ∈ frontier K} :=
    fun p => ⟨rangeFactorization f (p,1),hFront p⟩
  have hbC₀ : Continuous (fun p : BoundaryWalkSpace N R => f (p, 1)) :=
    f.continuous.comp (continuous_id.prodMk continuous_const)
  have hbC : Continuous b := (hbC₀.subtype_mk _).subtype_mk _
  have hbInj : Injective b := by
    intro p q hpq
    have h := hInj (show (0 : ℝ) < (1 : I).val by norm_num)
      (show (0 : ℝ) < (1 : I).val by norm_num)
      (congrArg (fun x : {x : K // x.val ∈ frontier K} => x.val.val) hpq)
    exact congrArg Prod.fst h
  have hbSurj : Surjective b := by
    rintro ⟨⟨x,p,rfl⟩,hp⟩
    have ht : p.2 = 1 := by
      apply Subtype.ext
      apply le_antisymm p.2.property.2
      by_contra! ht
      exact hp.2 (hInterior.symm ▸ mem_image_of_mem f ht)
    use p.1
    exact Subtype.ext (Subtype.ext (congrArg f (Prod.ext rfl ht.symm)))
  let B := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b ⟨hbInj,hbSurj⟩) hbC
  obtain ⟨r,hr,hb⟩ := ribbon_relative_deformation N R f hZero hAway hInj
    (hS.trans interior_subset)
  let D : NeighborhoodData N := ⟨R,K,hK,hClosed,hS,B,r,hr,hb⟩
  let H := (positiveRibbonRadius (BoundaryWalkSpace N R)).trans
    (ribbonPositiveHomeomorph N R f hZero hAway hInj)
  refine ⟨D,rfl,⟨H,?_⟩,rfl,fun _ => rfl⟩
  intro p
  have he := positiveRibbonRadius_zero (BoundaryWalkSpace N R) p
  apply Subtype.ext
  have h := congrArg f he
  exact h

/-- A compact embedded ribbon supplies every field of the original collared
regular neighborhood at once. Both its frontier and the zero-collar marking
use the literal actual boundary-walk coordinate of that ribbon. -/
theorem collared_neighborhood_of_ribbon {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (f : C(BoundaryWalkSpace N R × I, OrbitSurface Γ))
    (hZero : ∀ p, f (p, 0) = boundaryWalk N R p)
    (hAway : ∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → f p ∉ N.support)
    (hInj : InjOn f {p | 0 < p.2.val})
    (hInterior : interior (range f) = f '' {p | p.2.val < 1})
    (hClosed : closure (interior (range f)) = range f) :
    ∃ D : NeighborhoodData N, D.region = range f ∧ NeighborhoodSpineCollars D := by
  obtain ⟨D,hD,hC,_⟩ := collared_neighborhood_of_ribbon_with_marking
    N R f hZero hAway hInj hInterior hClosed
  exact ⟨D,hD,hC⟩

private theorem closure_unitInterval_Iio (a : I) (ha : 0 < a.val) :
    closure (Iio a) = Iic a := by
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have he : (Subtype.val : I → ℝ) '' Iio a = Ico 0 a.val := by
    ext r
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property.1,hz⟩
    · intro hr
      exact ⟨⟨r,⟨hr.1,hr.2.le.trans a.property.2⟩⟩,hr.2,rfl⟩
  rw [he,closure_Ico ha.ne]
  exact Set.ext fun z => ⟨fun h => h.2,fun h => ⟨z.property.1,h⟩⟩

private theorem closure_unitInterval_Ioi (a : I) (ha : a.val < 1) :
    closure (Ioi a) = Ici a := by
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have he : (Subtype.val : I → ℝ) '' Ioi a = Ioc a.val 1 := by
    ext r
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.property.2⟩
    · intro hr
      exact ⟨⟨r,⟨a.property.1.trans hr.1.le,hr.2⟩⟩,hr.1,rfl⟩
  rw [he,closure_Ioc ha.ne]
  exact Set.ext fun z => ⟨fun h => h.1,fun h => ⟨h,z.property.2⟩⟩

/-- An inflated ambient ribbon can be cut at any interior level. Its ambient
interior and closed frontier follow from the compact quotient and the actual
radial coordinate, before the complete regular-neighborhood data are assembled. -/
theorem collared_neighborhood_of_open_ribbon_with_marking {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (f : C(BoundaryWalkSpace N R × I, OrbitSurface Γ))
    (hZero : ∀ p, f (p, 0) = boundaryWalk N R p)
    (hAway : ∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → f p ∉ N.support)
    (hInj : InjOn f {p | 0 < p.2.val})
    (hOpen : IsOpen (f '' {p | p.2.val < 1}))
    (a : I) (ha₀ : 0 < a.val) (ha₁ : a.val < 1) :
    ∃ D : NeighborhoodData N, D.region = f '' {p | p.2 ≤ a} ∧
      NeighborhoodSpineCollars D ∧
      frontier D.region = range (fun p : BoundaryWalkSpace N R => f (p, a)) ∧
      MarkedRibbonFrontierAt D R (fun p => f (p,a)) := by
  letI := compact_boundaryWalkSpace N R
  let W := BoundaryWalkSpace N R
  let K := f '' {p | p.2 ≤ a}
  let O := f '' {p | p.2.val < 1}
  let O₀ := f '' {p | p.2 < a}
  have hScalePos (p : W × I) (hp : 0 < p.2.val) : 0 < (a * p.2).val :=
    mul_pos ha₀ hp
  let g : C(W × I, OrbitSurface Γ) :=
    ⟨fun p => f (p.1,a * p.2),f.continuous.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))⟩
  have hRad (p p' : W × I) (h : f p = f p') : p.2 = p'.2 := by
    rcases ribbon_zero_fibre N R f hZero hAway hInj h with he | ⟨h₀,h₀'⟩
    · exact congrArg Prod.snd he
    · exact h₀.trans h₀'.symm
  have hm (s : Set I) (p : W × I) : f p ∈ f '' {q : W × I | q.2 ∈ s} ↔ p.2 ∈ s := by
    constructor
    · rintro ⟨q,hq,he⟩
      exact (hRad q p he) ▸ hq
    · exact fun hp => mem_image_of_mem f hp
  have hScale (p : W × I) : a * p.2 ≤ a := by
    change a.val * p.2.val ≤ a.val
    exact (mul_le_mul_of_nonneg_left p.2.property.2 ha₀.le).trans_eq (mul_one _)
  have hScaleLt (p : W × I) (hp : p.2.val < 1) : a * p.2 < a := by
    change a.val * p.2.val < a.val
    exact (mul_lt_mul_of_pos_left hp ha₀).trans_eq (mul_one _)
  have hLift (p : W × I) (hp : p.2 ≤ a) :
      ∃ t : I, a * t = p.2 ∧ (p.2 < a → t.val < 1) := by
    let t : I := ⟨p.2.val / a.val,⟨div_nonneg p.2.property.1 ha₀.le,
      (div_le_one ha₀).mpr hp⟩⟩
    refine ⟨t,Subtype.ext ?_,fun h => (div_lt_one ha₀).mpr h⟩
    change a.val * (p.2.val / a.val) = p.2.val
    rw [mul_comm,div_mul_cancel₀ _ ha₀.ne']
  have hK : range g = K := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(p.1,a * p.2),hScale p,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨t,ht,_⟩ := hLift p hp
      exact ⟨(p.1,t),by change f (p.1,a * t) = f p; rw [ht]⟩
  have hO₀ : g '' {p | p.2.val < 1} = O₀ := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(p.1,a * p.2),hScaleLt p hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      have hpa : p.2 < a := hp
      obtain ⟨t,ht,hlt⟩ := hLift p hpa.le
      exact ⟨(p.1,t),hlt hpa,by change f (p.1,a * t) = f p; rw [ht]⟩
  let q : (W × I) → range f := rangeFactorization f
  have hq := IsQuotientMap.of_surjective_continuous
    (rangeFactorization_surjective (f := f))
    (show Continuous q from f.continuous.subtype_mk _)
  have hO₀sub : O₀ ⊆ O := image_mono fun p hp => lt_trans hp ha₁
  have hOpenRel : IsOpen (Subtype.val ⁻¹' O₀ : Set (range f)) := by
    apply hq.isOpen_preimage.mp
    have he : q ⁻¹' (Subtype.val ⁻¹' O₀) = (Prod.snd : W × I → I) ⁻¹' Iio a :=
      Set.ext (hm (Iio a))
    rw [he]
    exact isOpen_Iio.preimage continuous_snd
  let j : O → range f := fun z => ⟨z.val,image_subset_range _ _ z.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hOpen₀ := hOpenRel.preimage hj
  have hOpen₀' := hOpen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp hOpen₀
  have hOpenImg : (Subtype.val : O → OrbitSurface Γ) '' (j ⁻¹' (Subtype.val ⁻¹' O₀)) = O₀ := by
    ext x
    exact ⟨fun ⟨p,hp,he⟩ => he ▸ hp,fun hx => ⟨⟨x,hO₀sub hx⟩,hx,rfl⟩⟩
  rw [hOpenImg] at hOpen₀'
  have hBelow : O₀ ⊆ K := by
    apply image_mono
    intro p hp
    exact (show p.2 < a from hp).le
  have hInt : interior K = O₀ := by
    apply le_antisymm _ (interior_maximal hBelow hOpen₀')
    intro x hx
    obtain ⟨p,hp,rfl⟩ := interior_subset hx
    by_contra hnot
    have he : p.2 = a := le_antisymm hp (le_of_not_gt fun h => hnot (mem_image_of_mem f h))
    let path : I → OrbitSurface Γ := fun t => f (p.1,t)
    have hpath : Continuous path := f.continuous.comp (continuous_const.prodMk continuous_id)
    have hBad : path '' Ioi a ⊆ Kᶜ := by
      rintro _ ⟨t,ht,rfl⟩
      exact fun hz => (not_le_of_gt (show a < t from ht))
        (show t ≤ a from (hm (Iic a) (p.1,t)).mp hz)
    have ha : a ∈ closure (Ioi a) := by
      rw [closure_unitInterval_Ioi a ha₁]
      exact (show a ≤ a from le_rfl)
    have hx' : path a ∈ closure Kᶜ := closure_mono hBad
      (image_closure_subset_closure_image hpath (mem_image_of_mem path ha))
    rw [closure_compl] at hx'
    have hp' : p = (p.1,a) := Prod.ext rfl he
    apply hx'
    change f (p.1,a) ∈ interior K
    have heVal := congrArg f hp'
    rw [←heVal]
    exact hx
  have hReg : closure O₀ = K := by
    have hKclosed : IsClosed K := hK ▸ (isCompact_range g.continuous).isClosed
    refine le_antisymm (closure_minimal hBelow hKclosed) ?_
    rintro _ ⟨p,hp,rfl⟩
    let path : I → OrbitSurface Γ := fun t => f (p.1,t)
    have hpath : Continuous path := f.continuous.comp (continuous_const.prodMk continuous_id)
    have hImage : path '' Iio a ⊆ O₀ := by
      rintro _ ⟨t,ht,rfl⟩
      exact mem_image_of_mem f ht
    have hp' : p.2 ∈ closure (Iio a) := by rw [closure_unitInterval_Iio a ha₀]; exact hp
    exact closure_mono hImage
      (image_closure_subset_closure_image hpath (mem_image_of_mem path hp'))
  have hgZero (p : W) : g (p,0) = boundaryWalk N R p := by
    change f (p,a * 0) = _
    rw [mul_zero,hZero]
  have hgAway (p : W × I) (hp : 0 < p.2.val) : g p ∉ N.support :=
    hAway (p.1,a * p.2) (hScalePos p hp)
  have hgInj : InjOn g {p | 0 < p.2.val} := by
    intro p hp p' hp' he
    have h := hInj (hScalePos p hp) (hScalePos p' hp') he
    have hFirst := congrArg (fun z : W × I => z.1) h
    have hSecond := congrArg (fun z : W × I => z.2.val) h
    exact Prod.ext hFirst (Subtype.ext (mul_left_cancel₀ ha₀.ne' hSecond))
  obtain ⟨D,hD,hC,hMark⟩ := collared_neighborhood_of_ribbon_with_marking N R g hgZero hgAway hgInj
    (hK.symm ▸ hInt.trans hO₀.symm) (by rw [hK,hInt,hReg])
  have hRegion := hD.trans hK
  refine ⟨D,hRegion,hC,?_,?_⟩
  have hKClosed : IsClosed K := hReg ▸ isClosed_closure
  rw [hRegion,frontier,hKClosed.closure_eq,hInt]
  ext x
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,hx⟩
    have he : p.2 = a := le_antisymm hp (le_of_not_gt fun h => hx (mem_image_of_mem f h))
    exact ⟨p.1,congrArg f (Prod.ext rfl he.symm)⟩
  · rintro ⟨p,rfl⟩
    have hp : (p,a) ∈ {q : W × I | q.2 ≤ a} := by
      change a ≤ a
      exact le_rfl
    exact ⟨mem_image_of_mem f hp,fun h => (lt_irrefl a) ((hm (Iio a) (p,a)).mp h)⟩
  · obtain ⟨hR,hRead⟩ := hMark
    refine ⟨hR,fun p => (hRead p).trans ?_⟩
    change f (p,a * 1) = f (p,a)
    rw [mul_one]

/-- An inflated ambient ribbon can be cut at any interior level. Its ambient
interior and closed frontier follow from the compact quotient and the actual
radial coordinate, before the complete regular-neighborhood data are assembled. -/
theorem collared_neighborhood_of_open_ribbon_with_frontier {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (f : C(BoundaryWalkSpace N R × I, OrbitSurface Γ))
    (hZero : ∀ p, f (p, 0) = boundaryWalk N R p)
    (hAway : ∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → f p ∉ N.support)
    (hInj : InjOn f {p | 0 < p.2.val})
    (hOpen : IsOpen (f '' {p | p.2.val < 1}))
    (a : I) (ha₀ : 0 < a.val) (ha₁ : a.val < 1) :
    ∃ D : NeighborhoodData N, D.region = f '' {p | p.2 ≤ a} ∧
      NeighborhoodSpineCollars D ∧
      frontier D.region = range (fun p : BoundaryWalkSpace N R => f (p, a)) := by
  obtain ⟨D,hD,hC,hFront,_⟩ := collared_neighborhood_of_open_ribbon_with_marking
    N R f hZero hAway hInj hOpen a ha₀ ha₁
  exact ⟨D,hD,hC,hFront⟩

/-- The original collared neighborhood construction, with its prescribed
closed radial sublevel. -/
theorem collared_neighborhood_of_open_ribbon {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (f : C(BoundaryWalkSpace N R × I, OrbitSurface Γ))
    (hZero : ∀ p, f (p, 0) = boundaryWalk N R p)
    (hAway : ∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → f p ∉ N.support)
    (hInj : InjOn f {p | 0 < p.2.val})
    (hOpen : IsOpen (f '' {p | p.2.val < 1}))
    (a : I) (ha₀ : 0 < a.val) (ha₁ : a.val < 1) :
    ∃ D : NeighborhoodData N, D.region = f '' {p | p.2 ≤ a} ∧ NeighborhoodSpineCollars D := by
  obtain ⟨D,hD,hC,_⟩ := collared_neighborhood_of_open_ribbon_with_frontier
    N R f hZero hAway hInj hOpen a ha₀ ha₁
  exact ⟨D,hD,hC⟩

end WP.V5.Stage1.GeodesicNeighborhood
