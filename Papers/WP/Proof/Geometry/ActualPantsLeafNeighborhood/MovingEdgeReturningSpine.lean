import Papers.WP.Proof.Geometry.ActualExteriorArc.PhysicalLength
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic
import Papers.WP.Proof.External.GeodesicRegularNeighborhood

/-! The actual three-edge spine around an exterior arc returning to one waist. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Geometry.HyperbolicModel WP.Critical.ShortConfiguration
open WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.ExteriorArc WP.V5.Stage1.GeodesicNeighborhood
open WP.V5.Stage1.PrimitiveTransport PrimitiveAxisBridge
open WP.V5.Stage1.SupportRelativeCandidate
open scoped UpperHalfPlane MatrixGroups Classical

/-- The exact three edges of a recorded network. Their literal endpoints
and parametrizations are retained for physical deformations of the walk. -/
structure RecordedThreeEdges {X : Type*} [MetricSpace X] (N : EmbeddedNetwork.{_, 0} X)
    (start finish : Fin 3 → ℝ) (curve : Fin 3 → ℝ → X) where
  index : Fin 3 ≃ N.Edge
  start_eq : N.start ∘ index = start
  finish_eq : N.finish ∘ index = finish
  curve_eq : N.curve ∘ index = curve

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Subdivide the actual old waist at the two endpoints of the returning
arc. The waist is traversed once and the arc once in this geodesic spine. -/
private theorem returning_spine_with_cells
    (u a : ℝ → ℍ) (hu : Isometry u) (ha : Isometry a) (L b ℓ : ℝ)
    (hb : 0 < b) (hbL : b < L) (hℓ : 0 < ℓ)
    (hPer : Function.Periodic (OrbitSurface.projection Γ ∘ u) L)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ u) (Ico 0 L))
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) = OrbitSurface.projection Γ (u 0))
    (hbEnd : OrbitSurface.projection Γ (a ℓ) = OrbitSurface.projection Γ (u b))
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ range (OrbitSurface.projection Γ ∘ u)) :
    ∃ N : EmbeddedNetwork.{0,0} (OrbitSurface Γ), ProjectedGeodesicEdges Γ N ∧
      N.support = range (OrbitSurface.projection Γ ∘ u) ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      N.vertices.card = 2 ∧ Fintype.card N.Edge = 3 ∧ (∑ e : N.Edge, (N.finish e - N.start e)) = L + ℓ ∧
      (∀ e : N.Edge, N.curve e (N.start e) ≠ N.curve e (N.finish e)) ∧
      Nonempty (RecordedThreeEdges N ![0,b,0] ![b,L,ℓ]
        ![OrbitSurface.projection Γ ∘ u,OrbitSurface.projection Γ ∘ u,
          OrbitSurface.projection Γ ∘ a]) := by
  let p := OrbitSurface.projection Γ ∘ u
  let q := OrbitSurface.projection Γ ∘ a
  have hL : 0 < L := hb.trans hbL
  have hp0 : (0 : ℝ) ∈ Ico 0 L := ⟨le_rfl,hL⟩
  have hpb : b ∈ Ico 0 L := ⟨hb.le,hbL⟩
  have hEnd : p L = p 0 := by simpa only [zero_add] using hPer 0
  have havoids (t : ℝ) (ht : t ∈ Ico 0 L) (ht0 : t ≠ 0) (htb : t ≠ b) :
      p t ∉ ({p 0,p b} : Finset (OrbitSurface Γ)) := by
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact ht0 (hInj ht hp0 h)
    · exact htb (hInj ht hpb h)
  have hPdis : Disjoint (p '' Ioo 0 b) (p '' Ioo b L) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have h := hInj ⟨hs.1.le,hs.2.trans hbL⟩ ⟨hb.le.trans ht.1.le,ht.2⟩ he.symm
    exact (ne_of_lt (hs.2.trans ht.1)) h
  have hAway' : Disjoint (q '' Ioo 0 ℓ) (range p) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t,ht,rfl⟩
    exact hAway t ht
  let N : EmbeddedNetwork.{0,0} (OrbitSurface Γ) :=
    { vertices := {p 0,p b}
      Edge := Fin 3
      start := ![0,b,0]
      finish := ![b,L,ℓ]
      curve := ![p,p,q]
      interval_pos := by
        intro e
        fin_cases e <;> first | exact hb | exact hbL | exact hℓ
      lipschitz := by
        intro e
        fin_cases e <;> first
          | exact projected_geodesic_lipschitz Γ u hu
          | exact projected_geodesic_lipschitz Γ a ha
      start_vertex := by
        intro e
        fin_cases e
        · change p 0 ∈ ({p 0,p b} : Finset (OrbitSurface Γ))
          simp
        · change p b ∈ ({p 0,p b} : Finset (OrbitSurface Γ))
          simp
        · change q 0 ∈ ({p 0,p b} : Finset (OrbitSurface Γ))
          rw [show q 0 = p 0 from h₀]
          simp
      finish_vertex := by
        intro e
        fin_cases e
        · change p b ∈ ({p 0,p b} : Finset (OrbitSurface Γ))
          simp
        · change p L ∈ ({p 0,p b} : Finset (OrbitSurface Γ))
          rw [hEnd]
          simp
        · change q ℓ ∈ ({p 0,p b} : Finset (OrbitSurface Γ))
          rw [show q ℓ = p b from hbEnd]
          simp
      interval_injective := by
        intro e
        fin_cases e
        · change InjOn p (Ico 0 b)
          intro s hs t ht he
          exact hInj ⟨hs.1,hs.2.trans hbL⟩ ⟨ht.1,ht.2.trans hbL⟩ he
        · change InjOn p (Ico b L)
          intro s hs t ht he
          exact hInj ⟨hb.le.trans hs.1,hs.2⟩ ⟨hb.le.trans ht.1,ht.2⟩ he
        · change InjOn q (Ico 0 ℓ)
          intro s hs t ht he
          exact hArc ⟨hs.1,hs.2.le⟩ ⟨ht.1,ht.2.le⟩ he
      interior_avoids := by
        intro e
        fin_cases e
        · exact Set.disjoint_left.mpr (by
            rintro _ ⟨t,ht,rfl⟩
            exact havoids t ⟨ht.1.le,ht.2.trans hbL⟩ (ne_of_gt ht.1) (ne_of_lt ht.2))
        · exact Set.disjoint_left.mpr (by
            rintro _ ⟨t,ht,rfl⟩
            exact havoids t ⟨hb.le.trans ht.1.le,ht.2⟩ (ne_of_gt (hb.trans ht.1)) (ne_of_gt ht.1))
        · apply hAway'.mono_right
          intro x hx
          change x ∈ ({p 0,p b} : Finset (OrbitSurface Γ)) at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_range_self _
          · exact mem_range_self _
      interiors_disjoint := by
        intro e f hef
        have hleft : Disjoint (q '' Ioo 0 ℓ) (p '' Ioo 0 b) := hAway'.mono_right (image_subset_range _ _)
        have hright : Disjoint (q '' Ioo 0 ℓ) (p '' Ioo b L) := hAway'.mono_right (image_subset_range _ _)
        fin_cases e <;> fin_cases f <;> first
          | exact (hef rfl).elim
          | exact hPdis
          | exact hPdis.symm
          | exact hleft
          | exact hleft.symm
          | exact hright
          | exact hright.symm
      vertices_covered := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩ }
  refine ⟨N,?_,?_,?_,rfl,?_,?_,⟨Equiv.refl _,rfl,rfl,rfl⟩⟩
  · intro e
    fin_cases e <;> first | exact ⟨u,hu,fun _ => rfl⟩ | exact ⟨a,ha,fun _ => rfl⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp hx
      fin_cases e
      · exact Or.inl (mem_range_self _)
      · exact Or.inl (mem_range_self _)
      · exact Or.inr ⟨t,ht,rfl⟩
    · rintro (⟨t,rfl⟩ | ⟨t,ht,rfl⟩)
      · let t' := toIcoMod hL 0 t
        have ht' : t' ∈ Ico 0 L := toIcoMod_mem_Ico' hL t
        have he : p t' = p t := hPer.sub_zsmul_eq (toIcoDiv hL 0 t)
        by_cases ht'b : t' ≤ b
        · exact mem_iUnion.mpr ⟨(0 : Fin 3),t',⟨ht'.1,ht'b⟩,he⟩
        · exact mem_iUnion.mpr ⟨(1 : Fin 3),t',⟨le_of_not_ge ht'b,ht'.2.le⟩,he⟩
      · exact mem_iUnion.mpr ⟨(2 : Fin 3),t,ht,rfl⟩
  · have hne : p 0 ≠ p b := fun he => hb.ne (hInj hp0 hpb he)
    simp [N,hne]
  · rw [Fin.sum_univ_three]
    change b-0+(L-b)+(ℓ-0) = _
    ring
  · have hne : p 0 ≠ p b := fun he => hb.ne (hInj hp0 hpb he)
    intro e
    fin_cases e
    · exact hne
    · change p b ≠ p L
      rw [hEnd]
      exact hne.symm
    · change q 0 ≠ q ℓ
      rw [show q 0 = p 0 from h₀, show q ℓ = p b from hbEnd]
      exact hne

/-- The same actual returning spine retains all three written edges and
their literal parametrizations before choosing a boundary neighborhood. -/
theorem moving_edge_returning_spine_with_cells
    (u a : ℝ → ℍ) (hu : Isometry u) (ha : Isometry a) (L b ℓ : ℝ)
    (hb : 0 < b) (hbL : b < L) (hℓ : 0 < ℓ)
    (hPer : Function.Periodic (OrbitSurface.projection Γ ∘ u) L)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ u) (Ico 0 L))
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) = OrbitSurface.projection Γ (u 0))
    (hbEnd : OrbitSurface.projection Γ (a ℓ) = OrbitSurface.projection Γ (u b))
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ range (OrbitSurface.projection Γ ∘ u)) :
    ∃ N : EmbeddedNetwork.{0,0} (OrbitSurface Γ), ProjectedGeodesicEdges Γ N ∧
      N.support = range (OrbitSurface.projection Γ ∘ u) ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      N.vertices.card = 2 ∧ Fintype.card N.Edge = 3 ∧ (∑ e : N.Edge, (N.finish e - N.start e)) = L + ℓ ∧
      (∀ e : N.Edge, N.curve e (N.start e) ≠ N.curve e (N.finish e)) ∧
      Nonempty (RecordedThreeEdges N ![0,b,0] ![b,L,ℓ]
        ![OrbitSurface.projection Γ ∘ u,OrbitSurface.projection Γ ∘ u,
          OrbitSurface.projection Γ ∘ a]) := by
  exact returning_spine_with_cells Γ u a hu ha L b ℓ hb hbL hℓ hPer hInj hArc h₀ hbEnd hAway

/-- Subdivide the actual old waist at the two endpoints of the returning
arc. The waist is traversed once and the arc once in this geodesic spine. -/
theorem moving_edge_returning_spine
    (u a : ℝ → ℍ) (hu : Isometry u) (ha : Isometry a) (L b ℓ : ℝ)
    (hb : 0 < b) (hbL : b < L) (hℓ : 0 < ℓ)
    (hPer : Function.Periodic (OrbitSurface.projection Γ ∘ u) L)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ u) (Ico 0 L))
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) = OrbitSurface.projection Γ (u 0))
    (hbEnd : OrbitSurface.projection Γ (a ℓ) = OrbitSurface.projection Γ (u b))
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ range (OrbitSurface.projection Γ ∘ u)) :
    ∃ N : EmbeddedNetwork.{0,0} (OrbitSurface Γ), ProjectedGeodesicEdges Γ N ∧
      N.support = range (OrbitSurface.projection Γ ∘ u) ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      Fintype.card N.Edge = 3 ∧ (∑ e : N.Edge, (N.finish e - N.start e)) = L + ℓ ∧
      ∀ e : N.Edge, N.curve e (N.start e) ≠ N.curve e (N.finish e) := by
  obtain ⟨N,hN,hSupp,_,hEdge,hLen,hNoLoop,_⟩ :=
    returning_spine_with_cells Γ u a hu ha L b ℓ hb hbL hℓ hPer hInj hArc h₀ hbEnd hAway
  exact ⟨N,hN,hSupp,hEdge,hLen,hNoLoop⟩

/-- A literal waist parametrization and returning arc give one collared
network with the two waist segments and joining segment still individually
recorded. This allows a joint endpoint-compatible deformation. -/
theorem moving_edge_returning_collared_spine_with_parameterized_waist
    (u a : ℝ → ℍ) (hu : Isometry u) (ha : Isometry a) (L b ℓ : ℝ)
    (hb : 0 < b) (hbL : b < L) (hℓ : 0 < ℓ)
    (hPer : Function.Periodic (OrbitSurface.projection Γ ∘ u) L)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ u) (Ico 0 L))
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) = OrbitSurface.projection Γ (u 0))
    (h₁ : OrbitSurface.projection Γ (a ℓ) = OrbitSurface.projection Γ (u b))
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      range (OrbitSurface.projection Γ ∘ u))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hSub : range (OrbitSurface.projection Γ ∘ u) ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      N.support = range (OrbitSurface.projection Γ ∘ u) ∪
        (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      Nonempty (RecordedThreeEdges N ![0,b,0] ![b,L,ℓ]
        ![OrbitSurface.projection Γ ∘ u,OrbitSurface.projection Γ ∘ u,
          OrbitSurface.projection Γ ∘ a]) := by
  obtain ⟨N,hGeo,hSupport,hV,hE,_,_,hRecord⟩ :=
    returning_spine_with_cells Γ u a hu ha L b ℓ hb hbL hℓ hPer hInj hArc h₀ h₁ hAway
  obtain ⟨D,hDU,hCollar⟩ := WP.V5.Stage1.SupportRelativeClassical.collared_small_regular_neighborhood
    Γ N hGeo U hU (hSupport ▸ hSub)
  exact ⟨N,D,hSupport,hDU,hCollar,hV,(Nat.card_eq_fintype_card).trans hE,hRecord⟩

omit [IsCancelSMul Γ ℍ] in
private theorem boundary_walk_count_le_edges
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (hN : ∀ e : N.Edge, N.curve e (N.start e) ≠ N.curve e (N.finish e)) :
    Fintype.card (R.BoundaryCycle N) ≤ Fintype.card N.Edge := by
  have hFace (d : NetworkDart N) : R.face N d ≠ d := by
    intro he
    have h := R.face_adjacent N d
    rw [he] at h
    rcases d with ⟨e,b⟩
    cases b
    · exact hN e h
    · exact hN e h.symm
  have hTwo (c : R.BoundaryCycle N) : 2 ≤ (R.cycleDarts N c).card := by
    induction c using Quotient.ind with
    | _ d =>
      have hd : d ∈ R.cycleDarts N (R.dartCycle N d) := (R.mem_cycleDarts N _ _).mpr rfl
      have hf : R.face N d ∈ R.cycleDarts N (R.dartCycle N d) := by
        apply (R.mem_cycleDarts N _ _).mpr
        exact Quotient.sound ((Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl _ _))
      have hsub : ({d,R.face N d} : Finset (NetworkDart N)) ⊆ R.cycleDarts N (R.dartCycle N d) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hd
        · exact hf
      change 2 ≤ (R.cycleDarts N (R.dartCycle N d)).card
      simpa only [Finset.card_pair (hFace d).symm] using Finset.card_le_card hsub
  have hSum : (∑ c : R.BoundaryCycle N, (R.cycleDarts N c).card) = 2*Fintype.card N.Edge := by
    have h := R.sum_cycleDarts N (fun _ => (1:ℕ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at h
    calc
      _ = Fintype.card (NetworkDart N) := h
      _ = Fintype.card (N.Edge × Bool) := Fintype.card_congr (Equiv.refl _)
      _ = _ := by rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  have hBound : (∑ _ : R.BoundaryCycle N, (2:ℕ)) ≤ 2*Fintype.card N.Edge :=
    (Finset.sum_le_sum (fun c _ => hTwo c)).trans_eq hSum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hBound
  omega

/-- Thicken the literal waist and returning arc in the original quotient.
The full boundary-walk length retains the coefficient two per traversed
edge before tightening or identification of peripheral sides. -/
theorem moving_edge_returning_arc_collared_neighborhood_with_cells
    (γ : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ γ).axis)
      (Ico 0 (Classes.length Γ γ)))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ γ)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ γ)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ Classes.trace Γ γ)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hsub : Classes.trace Γ γ ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      N.support = Classes.trace Γ γ ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      N.vertices.card = 2 ∧ Fintype.card N.Edge = 3 ∧
      Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ c : D.rotation.BoundaryCycle N,
        ∑ d ∈ D.rotation.cycleDarts N c, (N.finish d.1 - N.start d.1)) =
        2*(Classes.length Γ γ + ℓ) := by
  let v := Classes.representative Γ γ
  let L := Classes.length Γ γ
  let p := OrbitSurface.projection Γ ∘ v.axis
  let q := OrbitSurface.projection Γ ∘ a
  have hL : 0 < L := Classes.length_pos Γ γ
  have hPer : Function.Periodic p L := rawAxis_projected_periodic Γ v
  have hTrace : Classes.trace Γ γ = range p := by
    change OrbitSurface.projection Γ '' range v.axis = _
    rw [range_comp]
  rw [hTrace] at h₀ h₁
  obtain ⟨s,hsEnd⟩ := h₀
  obtain ⟨t,htEnd⟩ := h₁
  let u := v.axis ∘ (fun x : ℝ => x+s)
  let f := OrbitSurface.projection Γ ∘ u
  have hfRange : range f = range p := by
    ext x
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨r+s,rfl⟩
    · rintro ⟨r,rfl⟩
      exact ⟨r-s,by change p (r-s+s) = p r; rw [sub_add_cancel]⟩
  have hu : Isometry u := v.isometry.comp (isometry_add_right s)
  have hfPer : Function.Periodic f L := by
    intro x
    change p (x+L+s) = p (x+s)
    rw [add_right_comm x L s]
    exact hPer (x+s)
  have hfInj : InjOn f (Ico 0 L) := by
    apply FreeLoops.injOn_Ico_of_period_congruence _ L hL
    intro x y he
    obtain ⟨n,hn⟩ := period_congruence_of_injOn p L hL hPer hs (x+s) (y+s) he
    exact ⟨n,by linarith⟩
  have hStart : q 0 = f 0 := by
    change OrbitSurface.projection Γ (a 0) = p (0+s)
    simpa only [zero_add] using hsEnd.symm
  let b := toIcoMod hL 0 (t-s)
  have hb : b ∈ Ico 0 L := toIcoMod_mem_Ico' hL (t-s)
  have hEnd : q ℓ = f b := by
    have h := hfPer.sub_zsmul_eq (x := t-s) (toIcoDiv hL 0 (t-s))
    change f b = f (t-s) at h
    rw [h]
    change OrbitSurface.projection Γ (a ℓ) = p (t-s+s)
    simpa only [sub_add_cancel] using htEnd.symm
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hb.1 ?_
    intro he
    have hEq := hArc ⟨le_rfl,hℓ.le⟩ ⟨hℓ.le,le_rfl⟩ (hStart.trans (he ▸ hEnd).symm)
    exact hℓ.ne' hEq.symm
  have hAway' (x : ℝ) (hx : x ∈ Ioo 0 ℓ) :
      OrbitSurface.projection Γ (a x) ∉ range f := by
    rw [hfRange,←hTrace]
    exact hAway x hx
  obtain ⟨N,hN,hSupp,hVertices,hEdges,hLen,hNoLoop,_⟩ := returning_spine_with_cells Γ u a hu ha L b ℓ hb0 hb.2 hℓ
    hfPer hfInj hArc hStart hEnd hAway'
  change N.support = range f ∪ q '' Icc 0 ℓ at hSupp
  rw [hfRange, ←hTrace] at hSupp
  obtain ⟨D,hDU,hCol⟩ := WP.V5.Stage1.SupportRelativeClassical.collared_small_regular_neighborhood
    Γ N hN U hU (hSupp ▸ hsub)
  refine ⟨N,D,hSupp,hDU,hCol,hVertices,hEdges,?_,?_⟩
  · exact (boundary_walk_count_le_edges Γ N D.rotation hNoLoop).trans_eq hEdges
  · rw [D.rotation.sum_boundary_weights N (fun e => N.finish e - N.start e), hLen]

/-- The original collar and walk budget on the same returning neighborhood. -/
theorem moving_edge_returning_arc_collared_neighborhood
    (γ : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ γ).axis)
      (Ico 0 (Classes.length Γ γ)))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ γ)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ γ)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ Classes.trace Γ γ)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hsub : Classes.trace Γ γ ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      N.support = Classes.trace Γ γ ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧ Fintype.card N.Edge = 3 ∧
      Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ c : D.rotation.BoundaryCycle N,
        ∑ d ∈ D.rotation.cycleDarts N c, (N.finish d.1 - N.start d.1)) =
        2*(Classes.length Γ γ + ℓ) := by
  obtain ⟨N,D,hSupp,hDU,hC,_,hE,hB,hWidth⟩ :=
    moving_edge_returning_arc_collared_neighborhood_with_cells Γ γ hs a ha ℓ hℓ
      hArc h₀ h₁ hAway U hU hsub
  exact ⟨N,D,hSupp,hDU,hC,hE,hB,hWidth⟩

/-- Retain the same length and count data when callers do not use the
physical boundary-to-spine collars. -/
theorem moving_edge_returning_arc_neighborhood
    (γ : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ γ).axis)
      (Ico 0 (Classes.length Γ γ)))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ γ)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ γ)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ Classes.trace Γ γ)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hsub : Classes.trace Γ γ ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      N.support = Classes.trace Γ γ ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ Fintype.card N.Edge = 3 ∧
      Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ c : D.rotation.BoundaryCycle N,
        ∑ d ∈ D.rotation.cycleDarts N c, (N.finish d.1 - N.start d.1)) =
        2*(Classes.length Γ γ + ℓ) := by
  obtain ⟨N,D,hsupp,hRegion,_hCollars,hEdge,hCount,hWidth⟩ :=
    moving_edge_returning_arc_collared_neighborhood Γ γ hs a ha ℓ hℓ hArc h₀ h₁ hAway U hU hsub
  exact ⟨N,D,hsupp,hRegion,hEdge,hCount,hWidth⟩

end WP.V5.Stage1.LeafNeighborhood
