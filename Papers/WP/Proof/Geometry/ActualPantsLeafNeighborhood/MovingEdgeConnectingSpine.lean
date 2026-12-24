import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles

/-! A connecting arc has a different actual spine: two old waist loops
joined by one bridge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Critical.ShortConfiguration
open WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.ExteriorArc WP.V5.Stage1.GeodesicNeighborhood
open WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.SupportRelativeCandidate
open scoped UpperHalfPlane MatrixGroups Classical

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] in
private theorem axis_from_waist_point (c : Classes.Primitive Γ)
    (h : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (p : OrbitSurface Γ) (hp : p ∈ Classes.trace Γ c) :
    ∃ u : ℝ → ℍ, Isometry u ∧ OrbitSurface.projection Γ (u 0) = p ∧
      range (OrbitSurface.projection Γ ∘ u) = Classes.trace Γ c ∧
      Function.Periodic (OrbitSurface.projection Γ ∘ u) (Classes.length Γ c) ∧
      InjOn (OrbitSurface.projection Γ ∘ u) (Ico 0 (Classes.length Γ c)) := by
  let v := Classes.representative Γ c
  let w := OrbitSurface.projection Γ ∘ v.axis
  let L := Classes.length Γ c
  have hTrace : Classes.trace Γ c = range w := by
    change OrbitSurface.projection Γ '' range v.axis = _
    rw [range_comp]
  obtain ⟨s,hs⟩ := hTrace ▸ hp
  let u := v.axis ∘ (fun t : ℝ => t+s)
  let q := OrbitSurface.projection Γ ∘ u
  have hPer : Function.Periodic w L := rawAxis_projected_periodic Γ v
  refine ⟨u,v.isometry.comp (isometry_add_right s),?_,?_,?_,?_⟩
  · change w (0+s) = p
    simpa only [zero_add] using hs
  · rw [hTrace]
    change range q = range w
    ext t
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨r+s,rfl⟩
    · rintro ⟨r,rfl⟩
      exact ⟨r-s,by change w (r-s+s) = w r; rw [sub_add_cancel]⟩
  · intro t
    change w (t+L+s) = w (t+s)
    rw [add_right_comm t L s]
    exact hPer (t+s)
  · apply FreeLoops.injOn_Ico_of_period_congruence _ L (Classes.length_pos Γ c)
    intro x y he
    obtain ⟨n,hn⟩ := period_congruence_of_injOn w L (Classes.length_pos Γ c) hPer h (x+s) (y+s) he
    exact ⟨n,by linarith⟩

private theorem bridge_triangle_rotation {X : Type*}
    (σ : Equiv.Perm (Fin 3 × Bool)) (start : Fin 3 × Bool → X)
    (hStart : ∀ d, start (σ d) = start d)
    (hCycle : ∀ d e, σ.SameCycle d e ↔ start d = start e)
    (x : Fin 3 × Bool) (j : Fin 3) (hNe : j ≠ x.1)
    (hFibre : ∀ d, start d = start x ↔ d = x ∨ d.1 = j) :
    ∃ b : Bool, σ x = (j,b) ∧ σ (j,!b) = x := by
  have hMove (d e : Fin 3 × Bool) (hne : d ≠ e) (he : start d = start e) :
      σ d ≠ d := by
    intro hFix
    obtain ⟨n,hn⟩ := (hCycle d e).mpr he
    exact hne ((Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hFix n).symm.trans hn)
  have hAlt : start (j,false) = start x := (hFibre _).mpr (Or.inr rfl)
  have hNoFix : σ x ≠ x := hMove x (j,false) (fun he => hNe (congrArg Prod.fst he).symm) hAlt.symm
  have hv := ((hFibre (σ x)).mp (hStart x)).resolve_left hNoFix
  let b := (σ x).2
  have hb : σ x = (j,b) := Prod.ext hv rfl
  have hOpp : (j,!b) ≠ x := fun he => hNe (congrArg Prod.fst he)
  have hOppStart : start (j,!b) = start x := (hFibre _).mpr (Or.inr rfl)
  refine ⟨b,hb,?_⟩
  by_contra h
  have hf := ((hFibre (σ (j,!b))).mp ((hStart _).trans hOppStart)).resolve_left h
  let d := (σ (j,!b)).2
  have hd : σ (j,!b) = (j,d) := Prod.ext hf rfl
  have hChoices : d = b ∨ d = !b := by
    cases (show Bool from d) <;> cases (show Bool from b) <;> simp
  rcases hChoices with he | he
  · rw [he,←hb] at hd
    exact hOpp (σ.injective hd)
  · rw [he] at hd
    exact hMove (j,!b) x hOpp hOppStart hd

private theorem boundary_count_of_four_dart_face {X : Type*} [MetricSpace X]
    (N : EmbeddedNetwork X) (R : NetworkRotation N)
    (hsix : Fintype.card (NetworkDart N) = 6)
    (c : R.BoundaryCycle N) (hc : 4 ≤ (R.cycleDarts N c).card) :
    Fintype.card (R.BoundaryCycle N) ≤ 3 := by
  have hSum := R.sum_cycleDarts N (fun _ => (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,hsix] at hSum
  let S := (Finset.univ : Finset (R.BoundaryCycle N)).erase c
  have hS : S.card + 1 = Fintype.card (R.BoundaryCycle N) :=
    (Finset.card_erase_add_one (Finset.mem_univ c)).trans Finset.card_univ
  have hTotal : (∑ q ∈ S, (R.cycleDarts N q).card) + (R.cycleDarts N c).card = 6 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ c)).trans hSum
  have hEach : S.card ≤ ∑ q ∈ S, (R.cycleDarts N q).card := by
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
      (Finset.sum_le_sum (s := S) (fun q _ => cycleDarts_card_pos N R q) :
        (∑ _ ∈ S, (1 : ℕ)) ≤ ∑ q ∈ S, (R.cycleDarts N q).card)
  omega

/-- The joining spine with both actual physical waist parametrizations
and its joining geodesic retained in the same recorded collar. -/
theorem moving_edge_connecting_collared_spine_with_parameterized_waists
    (c d : Classes.Primitive Γ)
    (u v a : ℝ → ℍ) (hu : Isometry u) (hv : Isometry v) (ha : Isometry a)
    (huPer : Function.Periodic (OrbitSurface.projection Γ ∘ u) (Classes.length Γ c))
    (hvPer : Function.Periodic (OrbitSurface.projection Γ ∘ v) (Classes.length Γ d))
    (huInj : InjOn (OrbitSurface.projection Γ ∘ u) (Ico 0 (Classes.length Γ c)))
    (hvInj : InjOn (OrbitSurface.projection Γ ∘ v) (Ico 0 (Classes.length Γ d)))
    (huRange : range (OrbitSurface.projection Γ ∘ u) = Classes.trace Γ c)
    (hvRange : range (OrbitSurface.projection Γ ∘ v) = Classes.trace Γ d)
    (hDis : Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (hu0 : OrbitSurface.projection Γ (u 0) = OrbitSurface.projection Γ (a 0))
    (hv0 : OrbitSurface.projection Γ (v 0) = OrbitSurface.projection Γ (a ℓ))
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ Classes.trace Γ c ∪ Classes.trace Γ d)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hsub : Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      N.support = Classes.trace Γ c ∪ Classes.trace Γ d ∪
        (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ t ∈ D.rotation.cycleDarts N q, (N.finish t.1 - N.start t.1)) =
        2*(Classes.length Γ c + Classes.length Γ d + ℓ) ∧
      N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      Nonempty (RecordedThreeEdges N ![0,0,0] ![Classes.length Γ c,Classes.length Γ d,ℓ]
        ![OrbitSurface.projection Γ ∘ u,OrbitSurface.projection Γ ∘ v,
          OrbitSurface.projection Γ ∘ a]) := by
  let π := OrbitSurface.projection Γ
  let r := π ∘ a
  let p := π ∘ u
  let q := π ∘ v
  let L := Classes.length Γ c
  let M := Classes.length Γ d
  have hL : 0 < L := Classes.length_pos Γ c
  have hM : 0 < M := Classes.length_pos Γ d
  have hpL : p L = p 0 := by simpa only [zero_add] using huPer 0
  have hqM : q M = q 0 := by simpa only [zero_add] using hvPer 0
  have hRange : Disjoint (range p) (range q) := by rwa [huRange,hvRange]
  have hArcAway : Disjoint (r '' Ioo 0 ℓ) (range p ∪ range q) := by
    rw [huRange,hvRange]
    exact Set.disjoint_left.mpr (by rintro _ ⟨t,ht,rfl⟩; exact hAway t ht)
  let N : EmbeddedNetwork.{0,0} (OrbitSurface Γ) :=
    { vertices := {p 0,q 0}
      Edge := Fin 3
      start := ![0,0,0]
      finish := ![L,M,ℓ]
      curve := ![p,q,r]
      interval_pos := by
        intro e
        fin_cases e <;> first | exact hL | exact hM | exact hℓ
      lipschitz := by
        intro e
        fin_cases e <;> first
          | exact projected_geodesic_lipschitz Γ u hu
          | exact projected_geodesic_lipschitz Γ v hv
          | exact projected_geodesic_lipschitz Γ a ha
      start_vertex := by
        intro e
        fin_cases e
        · change p 0 ∈ ({p 0,q 0} : Finset _)
          simp
        · change q 0 ∈ ({p 0,q 0} : Finset _)
          simp
        · change r 0 ∈ ({p 0,q 0} : Finset _)
          exact Finset.mem_insert.mpr (Or.inl hu0.symm)
      finish_vertex := by
        intro e
        fin_cases e
        · change p L ∈ ({p 0,q 0} : Finset _)
          rw [hpL]
          simp
        · change q M ∈ ({p 0,q 0} : Finset _)
          rw [hqM]
          simp
        · change r ℓ ∈ ({p 0,q 0} : Finset _)
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hv0.symm))
      interval_injective := by
        intro e
        fin_cases e
        · exact huInj
        · exact hvInj
        · change InjOn r (Ico 0 ℓ)
          intro s hs t ht he
          exact hArc ⟨hs.1,hs.2.le⟩ ⟨ht.1,ht.2.le⟩ he
      interior_avoids := by
        intro e
        fin_cases e
        · apply Set.disjoint_left.mpr
          rintro _ ⟨t,ht,rfl⟩ he
          change p t ∈ ({p 0,q 0} : Finset _) at he
          simp only [Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with he | he
          · exact (ne_of_gt ht.1) (huInj ⟨ht.1.le,ht.2⟩ ⟨le_rfl,hL⟩ he)
          · exact Set.disjoint_left.mp hRange (mem_range_self t) ⟨0,he.symm⟩
        · apply Set.disjoint_left.mpr
          rintro _ ⟨t,ht,rfl⟩ he
          change q t ∈ ({p 0,q 0} : Finset _) at he
          simp only [Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with he | he
          · exact Set.disjoint_left.mp hRange ⟨0,he.symm⟩ (mem_range_self t)
          · exact (ne_of_gt ht.1) (hvInj ⟨ht.1.le,ht.2⟩ ⟨le_rfl,hM⟩ he)
        · apply hArcAway.mono_right
          intro t ht
          change t ∈ ({p 0,q 0} : Finset _) at ht
          simp only [Finset.mem_insert,Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact Or.inl (mem_range_self _)
          · exact Or.inr (mem_range_self _)
      interiors_disjoint := by
        intro e f hef
        have hP : Disjoint (r '' Ioo 0 ℓ) (p '' Ioo 0 L) :=
          hArcAway.mono_right ((image_subset_range _ _).trans subset_union_left)
        have hQ : Disjoint (r '' Ioo 0 ℓ) (q '' Ioo 0 M) :=
          hArcAway.mono_right ((image_subset_range _ _).trans subset_union_right)
        have hPQ : Disjoint (p '' Ioo 0 L) (q '' Ioo 0 M) :=
          hRange.mono (image_subset_range _ _) (image_subset_range _ _)
        fin_cases e <;> fin_cases f <;> first
          | exact (hef rfl).elim
          | exact hP
          | exact hP.symm
          | exact hQ
          | exact hQ.symm
          | exact hPQ
          | exact hPQ.symm
      vertices_covered := by
        intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩ }
  have hGeo : ProjectedGeodesicEdges Γ N := by
    intro e
    fin_cases e <;> first
      | exact ⟨u,hu,fun _ => rfl⟩
      | exact ⟨v,hv,fun _ => rfl⟩
      | exact ⟨a,ha,fun _ => rfl⟩
  have hSupp : N.support = range p ∪ range q ∪ r '' Icc 0 ℓ := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp hx
      fin_cases e
      · exact Or.inl (Or.inl (mem_range_self _))
      · exact Or.inl (Or.inr (mem_range_self _))
      · exact Or.inr ⟨t,ht,rfl⟩
    · rintro ((⟨t,rfl⟩ | ⟨t,rfl⟩) | ⟨t,ht,rfl⟩)
      · let t' := toIcoMod hL 0 t
        have ht' := toIcoMod_mem_Ico' hL t
        exact mem_iUnion.mpr ⟨(0 : Fin 3),t',⟨ht'.1,ht'.2.le⟩,
          huPer.sub_zsmul_eq (toIcoDiv hL 0 t)⟩
      · let t' := toIcoMod hM 0 t
        have ht' := toIcoMod_mem_Ico' hM t
        exact mem_iUnion.mpr ⟨(1 : Fin 3),t',⟨ht'.1,ht'.2.le⟩,
          hvPer.sub_zsmul_eq (toIcoDiv hM 0 t)⟩
      · exact mem_iUnion.mpr ⟨(2 : Fin 3),t,ht,rfl⟩
  rw [huRange,hvRange] at hSupp
  obtain ⟨D,hDU,hCollars⟩ := WP.V5.Stage1.SupportRelativeClassical.collared_small_regular_neighborhood
    Γ N hGeo U hU (hSupp ▸ hsub)
  have hCount : Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 := by
    let S : Fin 3 × Bool → OrbitSurface Γ := dartStart N
    let σ : Equiv.Perm (Fin 3 × Bool) := D.rotation.successor
    let q₀ : Fin 3 × Bool := (2,true)
    let p₀ : Fin 3 × Bool := (2,false)
    have hpq : p 0 ≠ q 0 := fun he =>
      Set.disjoint_left.mp hRange (mem_range_self 0) ⟨0,he.symm⟩
    have hp : S p₀ = p 0 := hu0.symm
    have hq : S q₀ = q 0 := hv0.symm
    have hpLoop (b : Bool) : S (0,b) = p 0 := by
      cases b
      · rfl
      · exact hpL
    have hqLoop (b : Bool) : S (1,b) = q 0 := by
      cases b
      · rfl
      · exact hqM
    have hpFibre (e : Fin 3 × Bool) : S e = S p₀ ↔ e = p₀ ∨ e.1 = 0 := by
      obtain ⟨j,b⟩ := e
      fin_cases j
      · change S (0,b) = S p₀ ↔ (0,b) = p₀ ∨ (0 : Fin 3) = 0
        rw [hpLoop,hp]
        simp
      · change S (1,b) = S p₀ ↔ (1,b) = p₀ ∨ (1 : Fin 3) = 0
        rw [hqLoop,hp]
        simp [p₀,Ne.symm hpq]
      · cases b
        · change S p₀ = S p₀ ↔ p₀ = p₀ ∨ p₀.1 = 0
          simp
        · change S q₀ = S p₀ ↔ q₀ = p₀ ∨ q₀.1 = 0
          rw [hq,hp]
          simp [p₀,q₀,Ne.symm hpq]
    have hqFibre (e : Fin 3 × Bool) : S e = S q₀ ↔ e = q₀ ∨ e.1 = 1 := by
      obtain ⟨j,b⟩ := e
      fin_cases j
      · change S (0,b) = S q₀ ↔ (0,b) = q₀ ∨ (0 : Fin 3) = 1
        rw [hpLoop,hq]
        simp [q₀,hpq]
      · change S (1,b) = S q₀ ↔ (1,b) = q₀ ∨ (1 : Fin 3) = 1
        rw [hqLoop,hq]
        simp
      · cases b
        · change S p₀ = S q₀ ↔ p₀ = q₀ ∨ p₀.1 = 1
          rw [hp,hq]
          simp [p₀,q₀,hpq]
        · change S q₀ = S q₀ ↔ q₀ = q₀ ∨ q₀.1 = 1
          simp
    obtain ⟨m,hm₁,hm₂⟩ := bridge_triangle_rotation σ S D.rotation.start_eq D.rotation.vertex_cycles
      q₀ 1 (by decide) hqFibre
    obtain ⟨n,hn₁,hn₂⟩ := bridge_triangle_rotation σ S D.rotation.start_eq D.rotation.vertex_cycles
      p₀ 0 (by decide) hpFibre
    let x : NetworkDart N := p₀
    let y : NetworkDart N := (1,m)
    let z : NetworkDart N := q₀
    let w : NetworkDart N := (0,n)
    have hxy : D.rotation.face N x = y := hm₁
    have hyz : D.rotation.face N y = z := hm₂
    have hzw : D.rotation.face N z = w := hn₁
    let c := D.rotation.dartCycle N x
    have hY : D.rotation.dartCycle N y = c := hxy ▸ dartCycle_face N D.rotation x
    have hZ : D.rotation.dartCycle N z = c :=
      (hyz ▸ dartCycle_face N D.rotation y).trans hY
    have hW : D.rotation.dartCycle N w = c :=
      (hzw ▸ dartCycle_face N D.rotation z).trans hZ
    have hAll : ({x,y,z,w} : Finset (NetworkDart N)) ⊆ D.rotation.cycleDarts N c := by
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      apply (D.rotation.mem_cycleDarts N _ _).mpr
      rcases ht with rfl | rfl | rfl | rfl
      · rfl
      · exact hY
      · exact hZ
      · exact hW
    have hFour : ({x,y,z,w} : Finset (NetworkDart N)).card = 4 := by
      have hxy : x ≠ y := by
        change ((2,false) : Fin 3 × Bool) ≠ (1,m)
        exact fun h => (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst h)
      have hxz : x ≠ z := by
        change ((2,false) : Fin 3 × Bool) ≠ (2,true)
        decide
      have hxw : x ≠ w := by
        change ((2,false) : Fin 3 × Bool) ≠ (0,n)
        exact fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h)
      have hyz' : y ≠ z := by
        change ((1,m) : Fin 3 × Bool) ≠ (2,true)
        exact fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h)
      have hyw : y ≠ w := by
        change ((1,m) : Fin 3 × Bool) ≠ (0,n)
        exact fun h => (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.fst h)
      have hzw' : z ≠ w := by
        change ((2,true) : Fin 3 × Bool) ≠ (0,n)
        exact fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h)
      rw [Finset.card_insert_of_notMem (show x ∉ ({y,z,w} : Finset (NetworkDart N)) by simp [hxy,hxz,hxw]),
        Finset.card_insert_of_notMem (show y ∉ ({z,w} : Finset (NetworkDart N)) by simp [hyz',hyw]),
        Finset.card_insert_of_notMem (show z ∉ ({w} : Finset (NetworkDart N)) by simp [hzw']),
        Finset.card_singleton]
    have hSix : Fintype.card (NetworkDart N) = 6 :=
      (Fintype.card_congr (Equiv.refl (Fin 3 × Bool))).trans (by simp [Fintype.card_prod])
    exact boundary_count_of_four_dart_face N D.rotation hSix c
      (hFour ▸ Finset.card_le_card hAll)
  refine ⟨N,D,hSupp,hDU,hCollars,hCount,?_,?_,?_,⟨Equiv.refl _,rfl,rfl,rfl⟩⟩
  · have h := D.rotation.sum_boundary_weights N (fun e => N.finish e - N.start e)
    refine h.trans (congrArg (fun x : ℝ => 2*x) ?_)
    rw [Fin.sum_univ_three]
    change L-0+(M-0)+(ℓ-0) = _
    simp only [sub_zero, L, M]
  · have hpq : p 0 ≠ q 0 := fun h =>
      Set.disjoint_left.mp hRange (mem_range_self 0) ⟨0,h.symm⟩
    change ({p 0,q 0} : Finset (OrbitSurface Γ)).card=2
    rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hpq),Finset.card_singleton]
  · change Nat.card (Fin 3)=3
    exact Nat.card_fin 3

/-- The thickening of the actual two old waist loops and connecting arc,
with the literal bridge and both old lengths retained in the boundary budget. -/
theorem moving_edge_connecting_arc_collared_neighborhood_with_cells
    (c d : Classes.Primitive Γ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ d).axis)
      (Ico 0 (Classes.length Γ d)))
    (hDis : Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ Classes.trace Γ c ∪ Classes.trace Γ d)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hsub : Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      N.support = Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ t ∈ D.rotation.cycleDarts N q, (N.finish t.1 - N.start t.1)) =
        2*(Classes.length Γ c + Classes.length Γ d + ℓ) ∧
      N.vertices.card = 2 ∧ Nat.card N.Edge = 3 := by
  obtain ⟨u,hu,hu0,huRange,huPer,huInj⟩ :=
    axis_from_waist_point Γ c hc (OrbitSurface.projection Γ (a 0)) h₀
  obtain ⟨v,hv,hv0,hvRange,hvPer,hvInj⟩ :=
    axis_from_waist_point Γ d hd (OrbitSurface.projection Γ (a ℓ)) h₁
  obtain ⟨N,D,hN,hDU,hC,hCount,hLength,hV,hE,_⟩ :=
    moving_edge_connecting_collared_spine_with_parameterized_waists Γ c d u v a hu hv ha
      huPer hvPer huInj hvInj huRange hvRange hDis ℓ hℓ hArc hu0 hv0 hAway U hU hsub
  exact ⟨N,D,hN,hDU,hC,hCount,hLength,hV,hE⟩

/-- The original connecting neighborhood and literal boundary length. -/
theorem moving_edge_connecting_arc_collared_neighborhood
    (c d : Classes.Primitive Γ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ d).axis)
      (Ico 0 (Classes.length Γ d)))
    (hDis : Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉ Classes.trace Γ c ∪ Classes.trace Γ d)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hsub : Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      N.support = Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ t ∈ D.rotation.cycleDarts N q, (N.finish t.1 - N.start t.1)) =
        2*(Classes.length Γ c + Classes.length Γ d + ℓ) := by
  obtain ⟨N,D,hN,hDU,hC,hB,hLen,_,_⟩ :=
    moving_edge_connecting_arc_collared_neighborhood_with_cells Γ c d hc hd hDis a ha ℓ hℓ hArc h₀ h₁ hAway U hU hsub
  exact ⟨N,D,hN,hDU,hC,hB,hLen⟩

end WP.V5.Stage1.LeafNeighborhood
