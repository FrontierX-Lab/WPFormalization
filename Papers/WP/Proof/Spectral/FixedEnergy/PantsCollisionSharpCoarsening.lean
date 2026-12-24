import Papers.WP.Proof.Critical.DisjointPants.MovingEdgePreservedPants
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeBoundedRootMarker

/-! The cut obtained by gluing the original pants waists of a collision witness. -/

noncomputable section

open Set Finset WP.External WP.RandomGeometry
open scoped Classical BigOperators

namespace WP.V5.Stage1.FixedEnergy

variable {n r k m : ℕ} {D : MulticurveCutData n r} {E : MulticurveCutData n m}
  {old : Fin k ↪ Fin r} {fresh : Fin m ↪ Fin r}

/-- The component after forgetting the old pants waists consists exactly of
the fine root and the old pants leaves incident to it. In particular those
gluings create no genus and preserve every old cusp in the constituent pieces. -/
theorem coarsening_fiber_of_pants_waists
    (V : D.Gluing fresh E) (hSlots : ∀ e, e ∈ range old ↔ e ∉ range fresh)
    (leaf : Fin k → Fin D.components) (hleaf : ∀ i, PantsLeafData D (old i) (leaf i))
    (v : Fin D.components) (hv : ∀ i, v ≠ leaf i) :
    let oldAtRoot := univ.filter (fun i : Fin k => D.edgeVertex (old i, 0) = v ∨
      D.edgeVertex (old i, 1) = v)
    ((univ.filter (fun w => V.vertexMap w = V.vertexMap v)) =
      insert v (oldAtRoot.image leaf)) ∧
    (univ.filter (fun e => e ∉ range fresh ∧ V.vertexMap (D.edgeVertex (e, 0)) = V.vertexMap v)) =
      oldAtRoot.image old := by
  classical
  dsimp only
  let parent (i : Fin k) :=
    if D.edgeVertex (old i, 0) = leaf i then D.edgeVertex (old i, 1) else D.edgeVertex (old i, 0)
  let near := univ.filter (fun i : Fin k => D.edgeVertex (old i, 0) = v ∨
    D.edgeVertex (old i, 1) = v)
  have hEnds (i : Fin k) :
      (D.edgeVertex (old i, 0) = leaf i ∧ D.edgeVertex (old i, 1) = parent i) ∨
      (D.edgeVertex (old i, 1) = leaf i ∧ D.edgeVertex (old i, 0) = parent i) := by
    have he := (pantsLeaf_edge_iff D (old i) (leaf i) (hleaf i) (old i)).mpr rfl
    by_cases h : D.edgeVertex (old i, 0) = leaf i
    · exact Or.inl ⟨h, by simp only [parent, h, ite_true]⟩
    · exact Or.inr ⟨he.resolve_left h, by simp only [parent, h, ite_false]⟩
  have hParent_ne (i : Fin k) : parent i ≠ leaf i := by
    have h := Finset.notMem_empty (a := old i)
    rw [← (hleaf i).no_internal] at h
    intro he
    apply h
    simp only [MulticurveCutData.internalEdges, mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases hEnds i with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
    · exact ⟨h₀,h₁.trans he⟩
    · exact ⟨h₀.trans he,h₁⟩
  have hParentNotLeaf (i j : Fin k) : parent i ≠ leaf j := by
    intro he
    have hEdge : D.edgeVertex (old i, 0) = leaf j ∨ D.edgeVertex (old i, 1) = leaf j := by
      rcases hEnds i with ⟨_,h₁⟩ | ⟨_,h₀⟩
      · exact Or.inr (h₁.trans he)
      · exact Or.inl (h₀.trans he)
    have hij := old.injective ((pantsLeaf_edge_iff D (old j) (leaf j) (hleaf j) (old i)).mp hEdge)
    exact hParent_ne i (hij ▸ he)
  have hLeafInjective : Function.Injective leaf := by
    intro i j hij
    have he := (hleaf i).crossing
    rw [hij, (hleaf j).crossing, Finset.singleton_inj] at he
    exact old.injective he.symm
  have hNear (i : Fin k) : i ∈ near ↔ parent i = v := by
    simp only [near, mem_filter, Finset.mem_univ, true_and]
    have hl : leaf i ≠ v := (hv i).symm
    rcases hEnds i with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩ <;> simp only [h₀,h₁,hl,false_or,or_false]
  have hDeleted {a b : Fin D.components} (h : D.DeletedAdjacent fresh a b) :
      ∃ i, (a = parent i ∧ b = leaf i) ∨ (a = leaf i ∧ b = parent i) := by
    obtain ⟨e,he,hAB⟩ := h
    obtain ⟨i,rfl⟩ := (hSlots e).mpr he
    refine ⟨i,?_⟩
    rcases hEnds i with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
    · rw [h₀,h₁] at hAB
      rcases hAB with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Or.inr ⟨ha.symm,hb.symm⟩
      · exact Or.inl ⟨ha.symm,hb.symm⟩
    · rw [h₀,h₁] at hAB
      rcases hAB with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Or.inl ⟨ha.symm,hb.symm⟩
      · exact Or.inr ⟨ha.symm,hb.symm⟩
  have hMap (i : Fin k) : V.vertexMap (leaf i) = V.vertexMap (parent i) := by
    have h := V.deleted_same_vertex (old i) ((hSlots (old i)).mp ⟨i,rfl⟩)
    rcases hEnds i with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
    · simpa only [h₀,h₁] using h
    · simpa only [h₀,h₁] using h.symm
  have hFibre (w : Fin D.components) :
      V.vertexMap w = V.vertexMap v ↔ w = v ∨ ∃ i, parent i = v ∧ leaf i = w := by
    constructor
    · intro hw
      have path := V.fiber_connected v w hw.symm
      clear hw
      induction path with
      | refl => exact Or.inl rfl
      | tail _ hStep ih =>
        obtain ⟨i,hStep | hStep⟩ := hDeleted hStep
        · refine Or.inr ⟨i,?_,hStep.2.symm⟩
          rcases ih with ha | ⟨j,_,hj⟩
          · exact hStep.1.symm.trans ha
          · exact (hParentNotLeaf i j (hStep.1.symm.trans hj.symm)).elim
        · refine Or.inl (hStep.2.trans ?_)
          rcases ih with ha | ⟨j,hj,hjLeaf⟩
          · exact (hv i (ha.symm.trans hStep.1)).elim
          · have hij := hLeafInjective (hjLeaf.trans hStep.1)
            exact hij ▸ hj
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · rfl
      · exact (hMap i).trans (congrArg V.vertexMap hi)
  constructor
  · ext w
    change w ∈ univ.filter _ ↔ w ∈ insert v (near.image leaf)
    simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, hNear, hFibre]
  · ext e
    change e ∈ univ.filter _ ↔ e ∈ near.image old
    simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hNear]
    constructor
    · rintro ⟨he,hVert⟩
      obtain ⟨i,rfl⟩ := (hSlots e).mpr he
      refine ⟨i,?_,rfl⟩
      have hVP : V.vertexMap (parent i) = V.vertexMap v := by
        rcases hEnds i with ⟨h₀,_⟩ | ⟨_,h₀⟩
        · rw [h₀,hMap] at hVert
          exact hVert
        · rwa [h₀] at hVert
      rcases (hFibre _).mp hVP with hp | ⟨j,_,hj⟩
      · exact hp
      · exact (hParentNotLeaf i j hj.symm).elim
    · rintro ⟨i,hi,rfl⟩
      refine ⟨(hSlots _).mp ⟨i,rfl⟩,?_⟩
      rcases hEnds i with ⟨h₀,_⟩ | ⟨_,h₀⟩
      · rw [h₀,hMap,hi]
      · rw [h₀,hi]


open WP.Critical

/-- Gluing only the original waist interfaces produces exactly one of the
three collision types in Appendix V. All retained half-sides are counted,
including both sides when the same geodesic bounds the resulting piece twice. -/
theorem coarsened_pants_collision_profile
    (V : D.Gluing fresh E) (hSlots : ∀ e, e ∈ range old ↔ e ∉ range fresh)
    (leaf : Fin k → Fin D.components) (hleaf : ∀ i, PantsLeafData D (old i) (leaf i))
    (v : Fin D.components) (hv : ∀ i, v ≠ leaf i)
    (hGenus : D.genus v = 0) (hEnds : D.boundaryCount v = 3)
    (hOld : ∃ (i : Fin k) (b : Fin 2), D.edgeVertex (old i,b) = v)
    (hNew : let S := {s : Fin r × Fin 2 // s.1 ∉ range old ∧ D.edgeVertex s = v}
      Fintype.card S = 1 ∨ Fintype.card S = 2) :
    let c := V.vertexMap v
    E.genus c = 0 ∧ (univ.filter (fun a => V.vertexMap a = c)).card ≤ 3 ∧
      (((E.cuspSet {c}).card = 2 ∧ CutGraphData.degree E c = 2) ∨
       ((E.cuspSet {c}).card = 3 ∧ CutGraphData.degree E c = 1) ∨
       ((E.cuspSet {c}).card = 4 ∧ CutGraphData.degree E c = 1)) := by
  classical
  dsimp only at hNew ⊢
  let c := V.vertexMap v
  let near := univ.filter (fun i : Fin k => D.edgeVertex (old i,0) = v ∨ D.edgeVertex (old i,1) = v)
  let U := univ.filter (fun a => V.vertexMap a = c)
  let Old := {s : Fin r × Fin 2 // s.1 ∈ range old ∧ D.edgeVertex s = v}
  let New := {s : Fin r × Fin 2 // s.1 ∉ range old ∧ D.edgeVertex s = v}
  have hNear (i : Fin k) : i ∈ near ↔ D.edgeVertex (old i,0) = v ∨ D.edgeVertex (old i,1) = v := by
    simp [near]
  obtain ⟨hFiber,hFibreEdges⟩ := coarsening_fiber_of_pants_waists V hSlots leaf hleaf v hv
  change U = insert v (near.image leaf) at hFiber
  have hvImage : v ∉ near.image leaf := by
    rw [Finset.mem_image]
    exact fun ⟨i,_,hi⟩ => hv i hi.symm
  have hinjLeaf : Function.Injective leaf := by
    intro i j hij
    have hh := (hleaf i).crossing
    rw [hij,(hleaf j).crossing,Finset.singleton_inj] at hh
    exact old.injective hh.symm
  have hFiberCard : U.card = near.card + 1 := by
    rw [hFiber,card_insert_of_notMem hvImage,card_image_of_injective _ hinjLeaf]
  have hSumGenus : ∑ a ∈ U,D.genus a = 0 := by
    rw [hFiber,sum_insert hvImage,sum_image hinjLeaf.injOn,hGenus]
    simp only [fun i => (hleaf i).genus_zero,sum_const_zero,add_zero]
  have hG := V.genus_euler c
  change E.genus c + U.card =
    (∑ a ∈ U,D.genus a) +
      (univ.filter (fun e => e ∉ range fresh ∧ V.vertexMap (D.edgeVertex (e,0)) = c)).card + 1 at hG
  rw [hSumGenus,hFibreEdges,card_image_of_injective _ old.injective,hFiberCard] at hG
  change E.genus c + (near.card + 1) = 0 + near.card + 1 at hG
  have hC (a : Fin D.components) : (D.cuspSet {a}).card = CutGraphData.cuspCount D a := by
    simp only [MulticurveCutData.cuspSet,Finset.mem_singleton,CutGraphData.cuspCount,Fintype.card_subtype]
  have hCuspSum : (E.cuspSet {c}).card = (D.cuspSet {v}).card + 2*near.card := by
    have hCusps : E.cuspSet {c} = D.cuspSet U := by
      ext j
      simp only [MulticurveCutData.cuspSet,U,mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,V.cusp_eq]
    have hSum : (D.cuspSet U).card = ∑ a ∈ U, (D.cuspSet {a}).card := by
      simp only [MulticurveCutData.cuspSet,Finset.mem_singleton]
      exact (sum_card_fiberwise_eq_card_filter Finset.univ U D.cuspVertex).symm
    rw [hCusps,hSum,hFiber,sum_insert hvImage,sum_image hinjLeaf.injOn]
    simp only [fun i => (hleaf i).two_cusps,sum_const,nsmul_eq_mul]
    exact congrArg (fun j : ℕ => (D.cuspSet {v}).card + j) (Nat.mul_comm _ _)
  have hSlotsNe (i : Fin k) : ¬(D.edgeVertex (old i,0) = v ∧ D.edgeVertex (old i,1) = v) := by
    have hi := (pantsLeaf_edge_iff D (old i) (leaf i) (hleaf i) (old i)).mpr rfl
    rintro ⟨h₀,h₁⟩
    exact hv i (hi.elim (h₀.symm.trans ·) (h₁.symm.trans ·))
  let liftOld (i : ↥near) : Old :=
    ⟨(old i, if D.edgeVertex (old i,0) = v then 0 else 1), ⟨⟨i,rfl⟩,by
      split
      · exact ‹D.edgeVertex (old i,0) = v›
      · exact ((hNear i).mp i.property).resolve_left ‹¬D.edgeVertex (old i,0) = v›⟩⟩
  have hOldB : Function.Bijective liftOld := by
    constructor
    · intro i j he
      exact Subtype.ext (old.injective (congrArg (fun t : Old => t.val.1) he))
    · rintro ⟨⟨e,b⟩,⟨⟨i,he⟩,hb⟩⟩
      change old i = e at he
      subst e
      fin_cases b
      · change D.edgeVertex (old i,0) = v at hb
        refine ⟨⟨i,(hNear i).mpr (Or.inl hb)⟩, Subtype.ext ?_⟩
        change (old i, if D.edgeVertex (old i,0) = v then 0 else 1) = (old i, (0 : Fin 2))
        simp only [hb, ite_true]
      · change D.edgeVertex (old i,1) = v at hb
        have hn : D.edgeVertex (old i,0) ≠ v := fun h => hSlotsNe i ⟨h,hb⟩
        refine ⟨⟨i,(hNear i).mpr (Or.inr hb)⟩, Subtype.ext ?_⟩
        change (old i, if D.edgeVertex (old i,0) = v then 0 else 1) = (old i, (1 : Fin 2))
        simp only [hn, ite_false]
  have hOldCard : Fintype.card Old = near.card := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective liftOld hOldB)).symm
  have hDegree : CutGraphData.degree D v = near.card + Fintype.card New := by
    have he := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r × Fin 2)).filter (fun s => D.edgeVertex s = v))
      (fun s => s.1 ∈ range old)
    rw [← hOldCard]
    unfold CutGraphData.degree
    simp only [Old,New,Fintype.card_subtype,Finset.filter_filter,and_comm] at he ⊢
    exact he.symm
  let coarseSlot (s : Fin m × Fin 2) : Fin r × Fin 2 :=
    (fresh s.1, if V.flip s.1 then s.2.rev else s.2)
  have hCoarseRoot (s : Fin m × Fin 2) (hs : E.edgeVertex s = c) :
      D.edgeVertex (coarseSlot s) = v := by
    have hm : D.edgeVertex (coarseSlot s) ∈ U := by
      simpa only [U,mem_filter,Finset.mem_univ,true_and,coarseSlot,← V.edge_eq] using hs
    rw [hFiber,Finset.mem_insert,Finset.mem_image] at hm
    refine hm.resolve_right ?_
    rintro ⟨i,_,hi⟩
    have hTouch : D.edgeVertex (fresh s.1,0) = leaf i ∨ D.edgeVertex (fresh s.1,1) = leaf i := by
      have hh := hi.symm
      let b : Fin 2 := if V.flip s.1 then s.2.rev else s.2
      change D.edgeVertex (fresh s.1,b) = leaf i at hh
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with h | h
      · exact Or.inl (h ▸ hh)
      · exact Or.inr (h ▸ hh)
    have he := (pantsLeaf_edge_iff D (old i) (leaf i) (hleaf i) _).mp hTouch
    exact ((hSlots _).mp ⟨i,he.symm⟩) ⟨s.1,rfl⟩
  let liftNew (s : {s : Fin m × Fin 2 // E.edgeVertex s = c}) : New :=
    ⟨coarseSlot s, ⟨fun h => ((hSlots _).mp h) ⟨s.val.1,rfl⟩, hCoarseRoot s s.property⟩⟩
  have hNewB : Function.Bijective liftNew := by
    constructor
    · rintro ⟨⟨i,b⟩,hi⟩ ⟨⟨j,d⟩,hj⟩ he
      have hij : i = j := fresh.injective (congrArg (fun s : New => s.val.1) he)
      subst j
      have hs := congrArg (fun s : New => s.val.2) he
      change (if V.flip i then b.rev else b) = (if V.flip i then d.rev else d) at hs
      apply Subtype.ext
      cases hFlip : V.flip i
      · simp only [hFlip,Bool.false_eq_true,ite_false] at hs
        exact congrArg (Prod.mk i) hs
      · simp only [hFlip,ite_true] at hs
        have hb := congrArg Fin.rev hs
        simp only [Fin.rev_rev] at hb
        exact congrArg (Prod.mk i) hb
    · rintro ⟨⟨e,b⟩,⟨he,hb⟩⟩
      have hm : e ∈ range fresh := by
        by_contra hn
        exact he ((hSlots e).mpr hn)
      obtain ⟨i,hi⟩ := hm
      subst e
      let s : Fin m × Fin 2 := (i,if V.flip i then b.rev else b)
      have hRead : coarseSlot s = (fresh i,b) := by
        cases hFlip : V.flip i <;> simp only [coarseSlot,s,hFlip,Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
      have hs : E.edgeVertex s = c := by
        rw [show E.edgeVertex s = V.vertexMap (D.edgeVertex (coarseSlot s)) from V.edge_eq s.1 s.2,
          hRead,hb]
      exact ⟨⟨s,hs⟩,Subtype.ext hRead⟩
  have hNewCard : CutGraphData.degree E c = Fintype.card New :=
    Fintype.card_congr (Equiv.ofBijective liftNew hNewB)
  have hNearPos : 1 ≤ near.card := by
    obtain ⟨i,b,hi⟩ := hOld
    apply card_pos.mpr
    refine ⟨i,(hNear i).mpr ?_⟩
    fin_cases b
    · exact Or.inl hi
    · exact Or.inr hi
  have hFine := hEnds
  rw [CutGraphData.boundaryCount_eq,hDegree,←hC] at hFine
  change (D.cuspSet {v}).card + (near.card + Fintype.card New) = 3 at hFine
  change Fintype.card New = 1 ∨ Fintype.card New = 2 at hNew
  have hgE : E.genus c = 0 := by omega
  refine ⟨hgE,?_,?_⟩
  · change U.card ≤ 3
    rw [hFiberCard]
    omega
  · change ((E.cuspSet {c}).card = 2 ∧ CutGraphData.degree E c = 2) ∨
      ((E.cuspSet {c}).card = 3 ∧ CutGraphData.degree E c = 1) ∨
      ((E.cuspSet {c}).card = 4 ∧ CutGraphData.degree E c = 1)
    rw [hCuspSum,hNewCard]
    omega

end WP.V5.Stage1.FixedEnergy
