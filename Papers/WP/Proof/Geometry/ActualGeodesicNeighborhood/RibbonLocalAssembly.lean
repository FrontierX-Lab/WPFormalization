import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.DartRibbonGluing
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonInteriorOpenness
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonUniformWidth

/-! Compactness localizes a thin strip to its original parameters near
each zero fibre. A single common radial restriction then yields the
original collared neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology
open scoped unitInterval UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.External.ShortRegularNeighborhoodGeometry WP.V5.Stage1.SupportRelativeCandidate

/-- A thin continuous strip can approach a point only from a chosen
open neighborhood of that point's literal zero fibre. -/
theorem ribbon_zero_fibre_neighborhood {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace X] [T2Space X]
    (F : C(Y × I, X)) (x : X) (S : Set Y) (hS : IsOpen S)
    (hZero : ∀ p, F (p,0) = x → p ∈ S) :
    ∃ (V : Set X) (ε : ℝ), IsOpen V ∧ x ∈ V ∧ 0 < ε ∧
      ∀ (p : Y) (r : I), r.val < ε → F (p,r) ∈ V → p ∈ S := by
  let K := Sᶜ
  have hK : IsCompact K := hS.isClosed_compl.isCompact
  let W : Set (Y × (I × X)) := {p | F (p.1,p.2.1) ≠ p.2.2}
  have hW : IsOpen W := isOpen_ne_fun
    (F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (continuous_snd.comp continuous_snd)
  have hSub : K ×ˢ {((0 : I),x)} ⊆ W := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    have hq' : q = ((0 : I),x) := hq
    subst q
    exact fun he => hp (hZero p he)
  obtain ⟨A,B,_,hB,hKA,h0B,hAB⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW hSub
  obtain ⟨J,V,hJ,hJ₀,hV,hV₀,hJV⟩ :=
    mem_nhds_prod_iff'.mp (hB.mem_nhds (h0B (mem_singleton ((0 : I),x))))
  obtain ⟨ε,hε,hεJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds hJ₀)
  refine ⟨V,ε,hV,hV₀,hε,?_⟩
  intro p r hr hp
  by_contra h
  have hJr : r ∈ J := by
    apply hεJ
    change dist r.val (0 : ℝ) < ε
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg r.property.1] using hr
  have hn : (p,(r,F (p,r))) ∈ W :=
    hAB ⟨hKA h,hJV ⟨hJr,hp⟩⟩
  exact hn rfl

/-- The original marked frontier associated to the level of a labelled
family of original dart rails. -/
def MarkedDartFrontierAt {X : Type u} [MetricSpace X] {N : EmbeddedNetwork.{u,v} X}
    (D : NeighborhoodData N) (R : NetworkRotation N)
    (F : NetworkDart N → C(I × I, X)) (r : I) : Prop :=
  ∃ h : D.rotation = R, ∀ (d : NetworkDart N) (s : I),
    (D.boundaryHomeo (h.symm ▸ Quot.mk (boundaryWalkRelation N R) (d,s))).val.val = F d (s,r)

/-- Near each original support point one need only check the fibers of
the strips represented in its chosen parameter neighborhood. The local
coverage for each width then gives the exact collared neighborhood in U. -/
theorem collared_neighborhood_of_local_dart_ribbons_with_marking {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (F : (d : NetworkDart N) → C(I × I, OrbitSurface Γ))
    (hGlue : ∀ (d : NetworkDart N) (t : I), F d (1,t) = F (R.face N d) (0,t))
    (hFloor : ∀ (d : NetworkDart N) (s : I), F d (s,0) = dartPoint N (d,s))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hSU : N.support ⊆ U)
    (hLocal : ∀ x ∈ N.support,
      ∃ (S : Set (NetworkDart N × I)) (V : Set (OrbitSurface Γ)) (ε : ℝ),
        IsOpen S ∧ IsOpen V ∧ x ∈ V ∧ 0 < ε ∧
        (∀ p, dartPoint N p = x → p ∈ S) ∧
        (∀ p ∈ S, ∀ a : I, 0 < a.val → a.val < ε → F p.1 (p.2,a) ∈ V →
          F p.1 (p.2,a) ∉ N.support) ∧
        ∀ p ∈ S, ∀ q ∈ S, ∀ a b : I,
          0 < a.val → a.val < ε → 0 < b.val → b.val < ε →
          F p.1 (p.2,a) ∈ V → F q.1 (q.2,b) ∈ V → F p.1 (p.2,a) = F q.1 (q.2,b) →
          Quot.mk (boundaryWalkRelation N R) p = Quot.mk (boundaryWalkRelation N R) q ∧ a = b)
    (hCover : ∀ (ε : ℝ), 0 < ε → ∀ x ∈ N.support,
      ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ x ∈ V ∧
        V ⊆ ⋃ d, F d '' {p | p.2.val < ε})
    (η : ℝ) (hη : 0 < η) :
    ∃ (D : NeighborhoodData N) (r : I), D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      0 < r.val ∧ r.val < η ∧
      frontier D.region = ⋃ d : NetworkDart N, range (fun s : I => F d (s, r)) ∧
      MarkedDartFrontierAt D R F r := by
  let f := dartRibbon N R F hGlue
  have hZero (p : BoundaryWalkSpace N R) : f (p,0) = boundaryWalk N R p := by
    obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
    exact hFloor d s
  let M : NetworkDart N × (I × I) → OrbitSurface Γ := fun p => F p.1 p.2
  have hM : Continuous M := continuous_prod_of_discrete_left.mpr (fun d => (F d).continuous)
  let F' : C((NetworkDart N × I) × I, OrbitSurface Γ) :=
    ⟨fun p => F p.1.1 (p.1.2,p.2),hM.comp (Homeomorph.prodAssoc _ _ _).continuous⟩
  have hLoc : ∀ x ∈ N.support, ∃ (V : Set (OrbitSurface Γ)) (ε : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < ε ∧
      (∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → p.2.val < ε → f p ∈ V →
        f p ∉ N.support) ∧
      ∀ p q : BoundaryWalkSpace N R × I, 0 < p.2.val → p.2.val < ε →
        0 < q.2.val → q.2.val < ε → f p ∈ V → f q ∈ V → f p = f q → p = q := by
    intro x hx
    obtain ⟨S,V,ε,hS,hV,hxV,hε,hFibre,hAway,hInj⟩ := hLocal x hx
    obtain ⟨A,δ,hA,hxA,hδ,hNarrow⟩ := ribbon_zero_fibre_neighborhood F' x S hS
      (fun p hp => hFibre p ((hFloor p.1 p.2).symm.trans hp))
    refine ⟨A ∩ V,min δ ε,hA.inter hV,⟨hxA,hxV⟩,lt_min hδ hε,?_,?_⟩
    · rintro ⟨p,a⟩ ha₀ ha hV'
      obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
      exact hAway (d,s) (hNarrow (d,s) a (ha.trans_le (min_le_left _ _)) hV'.1)
        a ha₀ (ha.trans_le (min_le_right _ _)) hV'.2
    · rintro ⟨p,a⟩ ⟨q,b⟩ ha₀ ha hb₀ hb hp hq he
      obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
      obtain ⟨⟨e,t⟩,rfl⟩ := Quot.exists_rep q
      obtain ⟨he₀,he₁⟩ := hInj (d,s) (hNarrow (d,s) a (ha.trans_le (min_le_left _ _)) hp.1)
        (e,t) (hNarrow (e,t) b (hb.trans_le (min_le_left _ _)) hq.1) a b
        ha₀ (ha.trans_le (min_le_right _ _)) hb₀ (hb.trans_le (min_le_right _ _)) hp.2 hq.2 he
      exact Prod.ext he₀ he₁
  obtain ⟨ε,hε,hSmall,hAway,hInj⟩ := exists_uniform_ribbon_width N R f hZero U hU hSU hLoc
  let μ := min ε η
  have hμ : 0 < μ := lt_min hε hη
  let δ : I := ⟨min (μ/2) 1,le_min (by positivity) zero_le_one,min_le_right _ _⟩
  have hδ₀ : 0 < δ.val := lt_min (half_pos hμ) zero_lt_one
  have hδμ : δ.val < μ := (min_le_left (μ/2) 1).trans_lt (half_lt_self hμ)
  have hδε : δ.val < ε := hδμ.trans_le (min_le_left ε η)
  let g : C(BoundaryWalkSpace N R × I, OrbitSurface Γ) :=
    ⟨fun p => f (p.1,δ * p.2),f.continuous.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))⟩
  have hRadial (a : I) : (δ * a).val < ε :=
    ((mul_le_mul_of_nonneg_left a.property.2 hδ₀.le).trans_eq (mul_one _)).trans_lt hδε
  have hgZero (p : BoundaryWalkSpace N R) : g (p,0) = boundaryWalk N R p := by
    change f (p,δ * 0) = _
    simpa only [mul_zero] using hZero p
  have hgAway (p : BoundaryWalkSpace N R × I) (hp : 0 < p.2.val) : g p ∉ N.support :=
    hAway (p.1,δ * p.2) (mul_pos hδ₀ hp) (hRadial p.2)
  have hgInj : InjOn g {p | 0 < p.2.val} := by
    intro p hp q hq he
    have he' := hInj (show 0 < (δ * p.2).val ∧ (δ * p.2).val < ε from
      ⟨mul_pos hδ₀ hp,hRadial p.2⟩) (show 0 < (δ * q.2).val ∧ (δ * q.2).val < ε from
      ⟨mul_pos hδ₀ hq,hRadial q.2⟩) he
    have hFirst := congrArg (fun w : BoundaryWalkSpace N R × I => w.1) he'
    have hSecond : p.2 = q.2 := Subtype.ext
      (mul_left_cancel₀ hδ₀.ne' (congrArg (fun w : BoundaryWalkSpace N R × I => w.2.val) he'))
    exact Prod.ext hFirst hSecond
  have hgCover : N.support ⊆ interior (g '' {p | p.2.val < 1}) := by
    intro x hx
    obtain ⟨V,hV,hxV,hSub⟩ := hCover δ.val hδ₀ x hx
    apply interior_maximal _ hV hxV
    intro y hy
    obtain ⟨d,⟨⟨s,t⟩,ht,rfl⟩⟩ := mem_iUnion.mp (hSub hy)
    let a : I := ⟨t.val / δ.val,div_nonneg t.property.1 hδ₀.le,
      (div_le_one hδ₀).mpr ht.le⟩
    have ha : a.val < 1 := (div_lt_one hδ₀).mpr ht
    have he : δ * a = t := Subtype.ext (by
      change δ.val * (t.val / δ.val) = _
      rw [mul_comm,div_mul_cancel₀ _ hδ₀.ne'])
    refine ⟨(Quot.mk (boundaryWalkRelation N R) (d,s),a),ha,?_⟩
    exact congrArg (fun b => f (Quot.mk (boundaryWalkRelation N R) (d,s),b)) he
  have hgOpen := actual_ribbon_interior_open_of_spine_neighborhoods N R g hgZero hgInj hgCover
  let a : I := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨D,hD,hC,hFront,hMark⟩ := collared_neighborhood_of_open_ribbon_with_marking
    N R g hgZero hgAway hgInj hgOpen a (by norm_num [a]) (by norm_num [a])
  have ha₀ : 0 < a.val := by norm_num [a]
  have hRη : (δ*a).val < η := by
    change δ.val * a.val < η
    exact ((mul_le_mul_of_nonneg_left a.property.2 hδ₀.le).trans_eq (mul_one _)).trans_lt
      (hδμ.trans_le (min_le_right ε η))
  refine ⟨D,δ*a,?_,hC,mul_pos hδ₀ ha₀,hRη,?_,?_⟩
  · rw [hD]
    rintro _ ⟨⟨p,t⟩,_,rfl⟩
    exact hSmall (p,δ*t) (hRadial t)
  · rw [hFront]
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
      exact mem_iUnion.mpr ⟨d,mem_range_self s⟩
    · intro hx
      obtain ⟨d,s,rfl⟩ := mem_iUnion.mp hx
      exact mem_range_self (Quot.mk (boundaryWalkRelation N R) (d,s))
  · obtain ⟨hR,hRead⟩ := hMark
    exact ⟨hR,fun d s => hRead (Quot.mk (boundaryWalkRelation N R) (d,s))⟩

/-- Near each original support point one need only check the fibers of
the strips represented in its chosen parameter neighborhood. The local
coverage for each width then gives the exact collared neighborhood in U. -/
theorem collared_neighborhood_of_local_dart_ribbons_with_frontier {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (F : (d : NetworkDart N) → C(I × I, OrbitSurface Γ))
    (hGlue : ∀ (d : NetworkDart N) (t : I), F d (1,t) = F (R.face N d) (0,t))
    (hFloor : ∀ (d : NetworkDart N) (s : I), F d (s,0) = dartPoint N (d,s))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hSU : N.support ⊆ U)
    (hLocal : ∀ x ∈ N.support,
      ∃ (S : Set (NetworkDart N × I)) (V : Set (OrbitSurface Γ)) (ε : ℝ),
        IsOpen S ∧ IsOpen V ∧ x ∈ V ∧ 0 < ε ∧
        (∀ p, dartPoint N p = x → p ∈ S) ∧
        (∀ p ∈ S, ∀ a : I, 0 < a.val → a.val < ε → F p.1 (p.2,a) ∈ V →
          F p.1 (p.2,a) ∉ N.support) ∧
        ∀ p ∈ S, ∀ q ∈ S, ∀ a b : I,
          0 < a.val → a.val < ε → 0 < b.val → b.val < ε →
          F p.1 (p.2,a) ∈ V → F q.1 (q.2,b) ∈ V → F p.1 (p.2,a) = F q.1 (q.2,b) →
          Quot.mk (boundaryWalkRelation N R) p = Quot.mk (boundaryWalkRelation N R) q ∧ a = b)
    (hCover : ∀ (ε : ℝ), 0 < ε → ∀ x ∈ N.support,
      ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ x ∈ V ∧
        V ⊆ ⋃ d, F d '' {p | p.2.val < ε})
    (η : ℝ) (hη : 0 < η) :
    ∃ (D : NeighborhoodData N) (r : I), D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      0 < r.val ∧ r.val < η ∧
      frontier D.region = ⋃ d : NetworkDart N, range (fun s : I => F d (s, r)) := by
  obtain ⟨D,r,hDU,hC,hr,hrη,hFront,_⟩ :=
    collared_neighborhood_of_local_dart_ribbons_with_marking N R F hGlue hFloor U hU hSU
      hLocal hCover η hη
  exact ⟨D,r,hDU,hC,hr,hrη,hFront⟩

/-- For each original support point, the local fibre and coverage readouts
suffice for the collared neighborhood. -/
theorem collared_neighborhood_of_local_dart_ribbons {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (F : (d : NetworkDart N) → C(I × I, OrbitSurface Γ))
    (hGlue : ∀ (d : NetworkDart N) (t : I), F d (1,t) = F (R.face N d) (0,t))
    (hFloor : ∀ (d : NetworkDart N) (s : I), F d (s,0) = dartPoint N (d,s))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hSU : N.support ⊆ U)
    (hLocal : ∀ x ∈ N.support,
      ∃ (S : Set (NetworkDart N × I)) (V : Set (OrbitSurface Γ)) (ε : ℝ),
        IsOpen S ∧ IsOpen V ∧ x ∈ V ∧ 0 < ε ∧
        (∀ p, dartPoint N p = x → p ∈ S) ∧
        (∀ p ∈ S, ∀ a : I, 0 < a.val → a.val < ε → F p.1 (p.2,a) ∈ V →
          F p.1 (p.2,a) ∉ N.support) ∧
        ∀ p ∈ S, ∀ q ∈ S, ∀ a b : I,
          0 < a.val → a.val < ε → 0 < b.val → b.val < ε →
          F p.1 (p.2,a) ∈ V → F q.1 (q.2,b) ∈ V → F p.1 (p.2,a) = F q.1 (q.2,b) →
          Quot.mk (boundaryWalkRelation N R) p = Quot.mk (boundaryWalkRelation N R) q ∧ a = b)
    (hCover : ∀ (ε : ℝ), 0 < ε → ∀ x ∈ N.support,
      ∃ V : Set (OrbitSurface Γ), IsOpen V ∧ x ∈ V ∧
        V ⊆ ⋃ d, F d '' {p | p.2.val < ε}) :
    ∃ D : NeighborhoodData N, D.region ⊆ U ∧ NeighborhoodSpineCollars D := by
  obtain ⟨D,_,hDU,hC,_,_,_⟩ := collared_neighborhood_of_local_dart_ribbons_with_frontier
    N R F hGlue hFloor U hU hSU hLocal hCover 1 one_pos
  exact ⟨D,hDU,hC⟩

end WP.V5.Stage1.GeodesicNeighborhood
