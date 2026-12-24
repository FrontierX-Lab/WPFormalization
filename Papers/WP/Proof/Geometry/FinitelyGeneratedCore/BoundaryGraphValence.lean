import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.FiniteBoundaryGraph

/-! An actual finite interval graph of a closed one-manifold has no isolated vertex or leaf. -/

noncomputable section

open Set Metric Topology

namespace WP.V5.Stage1.FGCore

open WP.Topology.RationalNativeGraph

private theorem closed_interval_about_interior_point (t : unitInterval)
    (ht : t ∈ Ioo (0 : unitInterval) 1) (U : Set unitInterval) (hU : IsOpen U) (htU : t ∈ U) :
    ∃ a b : unitInterval, a < t ∧ t < b ∧ Icc a b ⊆ U := by
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htU)
  have ht0 : 0 < t.val := ht.1
  have ht1 : t.val < 1 := ht.2
  let δ := min (ε/2) (min (t.val/2) ((1-t.val)/2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos ht0) (half_pos (sub_pos.mpr ht1)))
  have hδt : δ ≤ t.val/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδone : δ ≤ (1-t.val)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let a : unitInterval := ⟨t.val - δ,by constructor <;> linarith⟩
  let b : unitInterval := ⟨t.val + δ,by constructor <;> linarith⟩
  refine ⟨a,b,?_ ,?_ ,?_⟩
  · change t.val - δ < t.val
    linarith
  · change t.val < t.val + δ
    linarith
  · intro p hp
    apply hSub
    have hl : t.val-δ ≤ p.val := hp.1
    have hr : p.val ≤ t.val+δ := hp.2
    have hδε : δ ≤ ε/2 := min_le_left _ _
    change dist p.val t.val < ε
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith,by linarith⟩

private theorem endpoint_of_embedded_arc_cannot_fill_two_sided_neighborhood
    {X : Type} [TopologicalSpace X] [T2Space X]
    (a b : C(unitInterval,X)) (ha : Function.Injective a) (hb : Function.Injective b)
    (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1)
    (U : Set X) (hU : IsOpen U) (htU : a t ∈ U) (hRange : U ⊆ range b) :
    a t ≠ b 0 ∧ a t ≠ b 1 := by
  obtain ⟨l,r,hl,hr,hI⟩ := closed_interval_about_interior_point t ht (a ⁻¹' U)
    (hU.preimage a.continuous) htU
  let I := Icc l r
  let B := (b.continuous.isClosedEmbedding hb).isEmbedding.toHomeomorph
  let g : C(I,unitInterval) := ⟨fun s => B.symm ⟨a s.val,hRange (hI s.property)⟩,
    B.symm.continuous.comp
      ((a.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hG : Function.Injective g :=
    fun s u h => Subtype.ext (ha (congrArg Subtype.val (B.symm.injective h)))
  let x : I := ⟨t,hl.le,hr.le⟩
  have hDiff : 0 < r.val-l.val := sub_pos.mpr (hl.trans hr)
  let L0 (s : unitInterval) : unitInterval :=
    ⟨l.val + (r.val-l.val)*s.val,by
      have hU := mul_le_mul_of_nonneg_left s.property.2 hDiff.le
      have hN := mul_nonneg hDiff.le s.property.1
      exact ⟨by linarith only [l.property.1,hN],by linarith only [r.property.2,hU]⟩⟩
  have hL0 (s : unitInterval) : L0 s ∈ I := by
    have hU := mul_le_mul_of_nonneg_left s.property.2 hDiff.le
    have hN := mul_nonneg hDiff.le s.property.1
    change l.val ≤ l.val + (r.val-l.val)*s.val ∧ l.val + (r.val-l.val)*s.val ≤ r.val
    exact ⟨by linarith,by linarith⟩
  let L : C(unitInterval,I) := ⟨fun s => ⟨L0 s,hL0 s⟩,
    ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  have hLI : Function.Injective L := by
    intro s u he
    apply Subtype.ext
    have hh := congrArg (fun j : I => j.val.val) he
    change l.val + (r.val-l.val)*s.val = l.val + (r.val-l.val)*u.val at hh
    exact mul_left_cancel₀ hDiff.ne' (add_left_cancel hh)
  let s := (t.val-l.val) / (r.val-l.val)
  have hs : (0 : ℝ) < s ∧ s < 1 :=
    ⟨div_pos (sub_pos.mpr hl) hDiff,(div_lt_one hDiff).mpr (sub_lt_sub_right (show t.val < r.val from hr) l.val)⟩
  let u : unitInterval := ⟨s,hs.1.le,hs.2.le⟩
  have hLu : L u = x := by
    apply Subtype.ext
    apply Subtype.ext
    change l.val + (r.val-l.val)*s = t.val
    dsimp [s]
    field_simp [hDiff.ne']; ring
  let G := g.comp L
  have hInt : (0 : unitInterval) < g x ∧ g x < (1 : unitInterval) := by
    have hInt' : (0 : unitInterval) < G u ∧ G u < (1 : unitInterval) := by
      rcases G.continuous.strictMono_of_inj_boundedOrder' (hG.comp hLI) with hm | hm
      · exact ⟨(G 0).property.1.trans_lt (hm hs.1),(hm hs.2).trans_le (G 1).property.2⟩
      · exact ⟨(G 1).property.1.trans_lt (hm hs.2),(hm hs.1).trans_le (G 0).property.2⟩
    change (0 : unitInterval) < g (L u) ∧ g (L u) < (1 : unitInterval) at hInt'
    rwa [hLu] at hInt'
  have hx (s : unitInterval) (h : a t = b s) : g x = s := by
    change B.symm _ = s
    apply B.injective
    rw [B.apply_symm_apply]
    exact Subtype.ext h
  exact ⟨fun h => hInt.1.ne (hx 0 h).symm,fun h => hInt.2.ne (hx 1 h)⟩

/-- The actual graph built from embedded frontier arcs has at least two
distinct edges at every vertex. A one-sided endpoint cannot be a local
origin in an open interval of the same physical frontier. -/
theorem native_graph_vertex_has_two_incident_edges
    {X V J : Type} [TopologicalSpace X] [T2Space X] [Finite V] [Finite J]
    (d : Data X V J) (hCarrier : d.carrier = univ)
    (hEdge : ∀ j, Function.Injective (d.arc j))
    (hArcs : ∀ x : X, ∃ a : C(unitInterval,X), Function.Injective a ∧
      x ∈ a '' Ioo (0 : unitInterval) 1) (v : V) :
    ∃ e f : J, e ≠ f ∧ (start d e = v ∨ finish d e = v) ∧
      (start d f = v ∨ finish d f = v) := by
  classical
  let x := d.vertex v
  let Q := {j : J | start d j ≠ v ∧ finish d j ≠ v}
  let U₀ := d.vertex '' {w : V | w ≠ v}
  let U₁ := ⋃ j : Q, range (d.arc j.val)
  let U := (U₀ ∪ U₁)ᶜ
  have hClosed₀ : IsClosed U₀ := ((Set.toFinite _).image _).isClosed
  have hClosed₁ : IsClosed U₁ := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (d.arc_continuous j.val)).isClosed
  have hOpen : IsOpen U := (hClosed₀.union hClosed₁).isOpen_compl
  have hxU : x ∈ U := by
    rintro (⟨w,hw,he⟩ | hx₁)
    · exact hw (d.vertex_injective he)
    · obtain ⟨j,t,ht⟩ := mem_iUnion.mp hx₁
      have hEnds : t = 0 ∨ t = 1 := by
        by_contra! h
        have ht0 : (0 : ℝ) < t.val :=
          lt_of_le_of_ne t.property.1 (fun he => h.1 (Subtype.ext he.symm))
        have ht1 : t.val < (1 : ℝ) :=
          lt_of_le_of_ne t.property.2 (fun he => h.2 (Subtype.ext he))
        exact d.avoids j.val t ht0 ht1 ⟨v,ht.symm⟩
      rcases hEnds with rfl | rfl
      · exact j.property.1 (d.vertex_injective
          ((congrArg Subtype.val (start_value d j.val)).trans ht))
      · exact j.property.2 (d.vertex_injective
          ((congrArg Subtype.val (finish_value d j.val)).trans ht))
  have hLocal (y : X) (hyU : y ∈ U) (hyX : y ≠ x) :
      ∃ j, (start d j = v ∨ finish d j = v) ∧ y ∈ range (d.arc j) := by
    have hCov : y ∈ range d.vertex ∪ ⋃ j, range (d.arc j) := by
      rw [d.cover,hCarrier]
      exact mem_univ _
    rcases hCov with ⟨w,hw⟩ | h
    · have hwN : w ≠ v := fun he => hyX (hw.symm.trans (congrArg d.vertex he))
      exact (hyU (Or.inl ⟨w,hwN,hw⟩)).elim
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      have hjQ : j ∉ Q := fun h => hyU (Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩))
      exact ⟨j,by simpa only [Q,mem_ofPred_eq,not_and_or,not_not] using hjQ,hj⟩
  obtain ⟨a,haInj,t,ht,hat⟩ := hArcs x
  have htU : t ∈ a ⁻¹' U := by
    change a t ∈ U
    rwa [hat]
  obtain ⟨l,r,hl,hr,hI⟩ := closed_interval_about_interior_point t ht (a ⁻¹' U)
    (hOpen.preimage a.continuous) htU
  have hlU : a l ∈ U := hI ⟨le_rfl,hl.le.trans hr.le⟩
  have hlNe : a l ≠ x := fun h => hl.ne (haInj (h.trans hat.symm))
  obtain ⟨j,hj,_⟩ := hLocal (a l) hlU hlNe
  by_contra hPair
  let b : C(unitInterval,X) := ⟨d.arc j,d.arc_continuous j⟩
  have hxEnds : x = b 0 ∨ x = b 1 := by
    rcases hj with h | h
    · exact Or.inl ((congrArg d.vertex h).symm.trans (congrArg Subtype.val (start_value d j)))
    · exact Or.inr ((congrArg d.vertex h).symm.trans (congrArg Subtype.val (finish_value d j)))
  have hRange : U ⊆ range b := by
    intro y hyU
    by_cases h : y = x
    · subst y
      exact hxEnds.elim (fun h => ⟨0,h.symm⟩) fun h => ⟨1,h.symm⟩
    · obtain ⟨i,hi,hR⟩ := hLocal y hyU h
      have he : i = j := by
        by_contra hNe
        exact hPair ⟨i,j,hNe,hi,hj⟩
      change y ∈ range (d.arc j)
      rwa [←he]
  have hNot := endpoint_of_embedded_arc_cannot_fill_two_sided_neighborhood
    a b haInj (hEdge j) t ht U hOpen htU hRange
  exact hxEnds.elim (fun h => hNot.1 (hat.trans h)) fun h => hNot.2 (hat.trans h)

end WP.V5.Stage1.FGCore
