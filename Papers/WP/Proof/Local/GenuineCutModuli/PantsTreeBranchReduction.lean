import Papers.WP.Proof.Local.GenuineCutModuli.PantsTreeIncidenceDegrees

/-! Each branch can be pushed to a leaf by elementary actual-slot changes.
If an intervening vertex is itself a branch, begin there instead. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 620000

open Set Function

namespace WP.V5.BoundaryRelabelProposal

open WP.RandomGeometry.PlanarCut

variable {n r k : ℕ}

/-- An opened tree retains the original signs, simple edge labels and trivalence. -/
structure OpenedPantsTree (n r k : ℕ) where
  incidence : Incidence n r (Fin k)
  trivalent : ∀ v : Fin k, Nat.card {s : Slot n r // incidence s = v} = 3
  isTree : (graph (pantsCutOfIncidence incidence)).IsTree
  edgeLabels : Injective (edgePair (pantsCutOfIncidence incidence))
  noLoops : ∀ j : Fin r, incidence (.inr (j,0)) ≠ incidence (.inr (j,1))

local notation "G[" T "]" => graph (pantsCutOfIncidence (T).incidence)
local notation "N[" T "]" => pantsVerticesWithoutCusps (T).incidence

private theorem oriented_halfSide {a : Incidence n r (Fin k)} {u v : Fin k}
    (h : (graph (pantsCutOfIncidence a)).Adj u v) :
    ∃ e : HalfEdge r, a (.inr e) = u ∧ a (.inr (e.1,e.2.rev)) = v := by
  obtain ⟨_,j,⟨h₀,h₁⟩ | ⟨h₀,h₁⟩⟩ := h
  · exact ⟨(j,0),h₀,h₁⟩
  · exact ⟨(j,1),h₀,h₁⟩

private theorem degree_branch (T : OpenedPantsTree n r k) (v : Fin k)
    (hv : v ∈ N[T]) :
    letI : Fintype (G[T].neighborSet v) := Fintype.ofFinite _
    G[T].degree v = 3 := by
  have h := pantsIncidence_cusp_card_add_degree T.incidence T.trivalent
    T.edgeLabels T.noLoops v
  let _ : IsEmpty {i : Fin n // T.incidence (.inl i) = v} :=
    ⟨fun i => (mem_pantsVerticesWithoutCusps _ _ |>.mp hv i.val) i.property⟩
  have hz : Nat.card {i : Fin n // T.incidence (.inl i) = v} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl inferInstance)
  simpa only [hz,zero_add] using h

private theorem exists_pants_branch_other_neighbor (T : OpenedPantsTree n r k)
    {v u : Fin k} (hv : v ∈ N[T]) (hu : G[T].Adj v u) :
    ∃ w : Fin k, G[T].Adj v w ∧ w ≠ u := by
  classical
  by_contra h
  let _ : Fintype (G[T].neighborSet v) := Fintype.ofFinite _
  have hOne : G[T].degree v = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨u,hu,fun w hw =>
      Classical.byContradiction fun hwu => h ⟨w,hw,hwu⟩⟩
  have hThree := degree_branch T v hv
  omega

private theorem cusp_exchange_keep (a : Incidence n r (Fin k)) (i : Fin n)
    (s : HalfEdge r) {j : Fin n} (h : j ≠ i) :
    (a ∘ Equiv.swap (Sum.inl i) (Sum.inr s)) (.inl j) = a (.inl j) := by
  apply congrArg a
  exact Equiv.swap_apply_of_ne_of_ne (fun h' => h (Sum.inl.inj h')) Sum.inl_ne_inr

/-- A finite slide chain reduces the number of branch vertices along a
path from a branch to any vertex carrying two distinct cusp labels. -/
theorem exists_pants_branch_reduction_on_path
    (T : OpenedPantsTree n r k) {v z : Fin k} (p : G[T].Walk v z)
    (hp : p.IsPath) (hv : v ∈ N[T])
    (hz : ∃ i j : Fin n, i ≠ j ∧ T.incidence (.inl i) = z ∧ T.incidence (.inl j) = z) :
    ∃ U : OpenedPantsTree n r k, Relation.ReflTransGen cuspSlide T.incidence U.incidence ∧
      N[U].card < N[T].card := by
  classical
  generalize he : p.length = m
  induction m using Nat.strong_induction_on generalizing T v z with
  | h m ih =>
    cases p with
    | nil =>
      obtain ⟨i,_,_,hi,_⟩ := hz
      exact ((mem_pantsVerticesWithoutCusps _ _ |>.mp hv i) hi).elim
    | @cons v u z hadj p =>
      have hPath := (SimpleGraph.Walk.cons_isPath_iff hadj p).mp hp
      have hLen : p.length < m := by simp at he; omega
      by_cases hu : u ∈ N[T]
      · exact ih p.length hLen T p hPath.1 hu hz rfl
      · have hu' : ∃ i : Fin n, T.incidence (.inl i) = u := by
          simpa only [mem_pantsVerticesWithoutCusps,not_forall,not_ne_iff] using hu
        obtain ⟨i,hi⟩ := hu'
        obtain ⟨e,he₀,he₁⟩ := oriented_halfSide hadj.symm
        obtain ⟨w,hw,hwu⟩ := exists_pants_branch_other_neighbor T hv hadj
        obtain ⟨s,hs₀,hs₁⟩ := oriented_halfSide hw
        let a := T.incidence
        have hiA : a (.inl i) = u := hi
        have heA : a (.inr (e.1,e.2.rev)) = v := he₁
        have hsA : a (.inr s) = v := hs₀
        have hsB : a (.inr (s.1,s.2.rev)) = w := hs₁
        have hvA : a (.inr s) ∈ pantsVerticesWithoutCusps a := by
          rw [hsA]
          exact hv
        let b := a ∘ Equiv.swap (Sum.inl i) (Sum.inr s)
        have hMove : cuspSlide a b := by
          refine ⟨i,e,.inr s,hi.trans he₀.symm,?_,hs₀.trans he₁.symm,?_,rfl⟩
          · change a (.inl i) ≠ a (.inr (e.1,e.2.rev))
            rw [hiA,heA]
            exact hadj.ne.symm
          · intro hEq
            have he' : s = (e.1,e.2.rev) := Sum.inr.inj hEq
            have hWord : (s.1,s.2.rev) = e := by
              rw [he']
              simp
            apply hwu
            rw [← hs₁,hWord,he₀]
        have hNew := pants_tree_incidence_branch_swap a i s T.isTree T.edgeLabels T.noLoops
          (by rw [hiA,hsA]; exact hadj.symm) (by rw [hiA,hsB]; exact hwu.symm)
        let U : OpenedPantsTree n r k :=
          ⟨b,cuspSlide_preserves_trivalence T.trivalent hMove,hNew.1,hNew.2.1,hNew.2.2.1⟩
        by_cases hMore : ∃ j : Fin n, j ≠ i ∧ a (.inl j) = u
        · obtain ⟨j,hji,hj⟩ := hMore
          have hDrop := pantsVerticesWithoutCusps_card_branch_to_leaf a i j hji.symm s
            (hj.trans hiA.symm) hvA
          change N[U].card + 1 = N[T].card at hDrop
          exact ⟨U,Relation.ReflTransGen.single hMove,by omega⟩
        · have hOne : ∀ j : Fin n, j ≠ i → a (.inl j) ≠ u :=
            fun j hj hj' => hMore ⟨j,hj,hj'⟩
          have hNo : u ∉ N[T] := hu
          have hNe : a (.inl i) ≠ a (.inr s) :=
            fun h => hadj.ne (hs₀.symm.trans (h.symm.trans hi))
          have hSet := pantsVerticesWithoutCusps_branch_swap a i s hNe
          have hSet' : N[U] = (N[T]).erase v ∪ {u} := by
            specialize hSet hvA
            rw [hiA,hsA] at hSet
            refine hSet.trans ?_
            ext x
            simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
            change ((x ≠ v ∧ x ∈ N[T]) ∨ x = u ∧
              (∀ j : Fin n, j ≠ i → a (.inl j) ≠ u)) ↔
              (x ≠ v ∧ x ∈ N[T]) ∨ x = u
            exact ⟨fun hx => hx.elim Or.inl (fun h => Or.inr h.1),
              fun hx => hx.elim Or.inl (fun h => Or.inr ⟨h,hOne⟩)⟩
          have hBranch : u ∈ N[U] := by rw [hSet']; simp
          have hCard : N[U].card = N[T].card := by
            have hInsert : (N[T]).erase v ∪ {u} = insert u ((N[T]).erase v) := by
              ext x
              simp
            rw [hSet',hInsert,Finset.card_insert_of_notMem (fun h =>
              hNo (Finset.mem_of_mem_erase h)),Finset.card_erase_add_one hv]
          obtain ⟨i₀,j₀,hij,hi₀,hj₀⟩ := hz
          have huz : u ≠ z := by
            intro h
            have hi₀' : a (.inl i₀) = u := hi₀.trans h.symm
            have hj₀' : a (.inl j₀) = u := hj₀.trans h.symm
            by_cases hii : i₀ = i
            · exact hOne j₀ (fun hji => hij (hii.trans hji.symm)) hj₀'
            · exact hOne i₀ hii hi₀'
          have hzNew : ∃ i j : Fin n, i ≠ j ∧ b (.inl i) = z ∧ b (.inl j) = z :=
            ⟨i₀,j₀,hij,(cusp_exchange_keep a i s (fun h => huz (hi.symm.trans (h ▸ hi₀)))).trans hi₀,
              (cusp_exchange_keep a i s (fun h => huz (hi.symm.trans (h ▸ hj₀)))).trans hj₀⟩
          have hTransfer (d : Sym2 (Fin k)) (hd : d ∈ p.edges) : d ∈ G[U].edgeSet := by
            apply SimpleGraph.edgeSet_mono hNew.2.2.2
            rw [SimpleGraph.edgeSet_deleteEdges]
            refine ⟨p.edges_subset_edgeSet hd,?_⟩
            intro hd'
            have hEq := mem_singleton_iff.mp hd'
            rw [hsA,hsB] at hEq
            rw [hEq] at hd
            exact hPath.2 (p.fst_mem_support_of_mem_edges hd)
          let q := p.transfer G[U] hTransfer
          have hPathQ : q.IsPath := by
            simpa only [q,SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_transfer] using hPath.1
          have hLenQ : q.length < m := by simpa only [q,SimpleGraph.Walk.length_transfer] using hLen
          obtain ⟨V,hChain,hDrop⟩ := ih q.length hLenQ U q hPathQ hBranch hzNew rfl
          exact ⟨V,(Relation.ReflTransGen.single hMove).trans hChain,hDrop.trans_eq hCard⟩


/-- Finite elementary slides make the internal opened pants tree a path
with every vertex, original cusp label and original half-side retained. -/
theorem exists_opened_pants_tree_without_branches (T : OpenedPantsTree n r k) :
    ∃ U : OpenedPantsTree n r k, Relation.ReflTransGen cuspSlide T.incidence U.incidence ∧
      N[U] = ∅ := by
  classical
  generalize hCard : N[T].card = m
  induction m using Nat.strong_induction_on generalizing T with
  | h m ih =>
    by_cases h : N[T] = ∅
    · exact ⟨T,Relation.ReflTransGen.refl,h⟩
    obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hBranch := degree_branch T v hv
    let _ : G[T].LocallyFinite := fun _ => Fintype.ofFinite _
    have _ : Nontrivial (Fin k) :=
      SimpleGraph.nontrivial_of_degree_ne_zero (by rw [hBranch]; decide)
    obtain ⟨z,hLeaf⟩ := T.isTree.exists_vert_degree_one_of_nontrivial
    have hCount := pantsIncidence_cusp_card_add_degree T.incidence T.trivalent
      T.edgeLabels T.noLoops z
    have hDegree (I : Fintype ((G[T]).neighborSet z)) :
        Nat.card ((G[T]).neighborSet z) = @SimpleGraph.degree (Fin k) (G[T]) z I := by
      let _ := I
      exact Nat.card_eq_fintype_card.trans (SimpleGraph.card_neighborSet_eq_degree _ _)
    have hN : Nat.card ((G[T]).neighborSet z) = 1 := (hDegree _).trans hLeaf
    have hCN : Nat.card {i : Fin n // T.incidence (.inl i) = z} + Nat.card ((G[T]).neighborSet z) = 3 :=
      (congrArg (Nat.card {i : Fin n // T.incidence (.inl i) = z} + ·) (hDegree _)).trans hCount
    have hTwo : Nat.card {i : Fin n // T.incidence (.inl i) = z} = 2 := by omega
    obtain ⟨i,j,hNot,_⟩ := Nat.card_eq_two_iff.mp hTwo
    have hDistinct : i.val ≠ j.val := fun hEq => hNot (Subtype.ext hEq)
    obtain ⟨p,hPath⟩ := T.isTree.connected.exists_isPath v z
    obtain ⟨U,hChain,hDrop⟩ := exists_pants_branch_reduction_on_path T p hPath hv
      ⟨i.val,j.val,hDistinct,i.property,j.property⟩
    obtain ⟨V,hNext,hDone⟩ := ih (N[U]).card (hCard ▸ hDrop) U rfl
    exact ⟨V,hChain.trans hNext,hDone⟩

/-- With every vertex carrying a leaf label, the opened tree has
internal degree at most two. -/
theorem opened_pants_tree_degree_le_two (T : OpenedPantsTree n r k)
    (h : N[T] = ∅) (v : Fin k) :
    letI : Fintype (G[T].neighborSet v) := Fintype.ofFinite _
    G[T].degree v ≤ 2 := by
  classical
  let _ : Fintype (G[T].neighborSet v) := Fintype.ofFinite _
  have hv : v ∉ N[T] := by simp [h]
  obtain ⟨i,hi⟩ : ∃ i : Fin n, T.incidence (.inl i) = v := by
    simpa only [mem_pantsVerticesWithoutCusps,not_forall,not_ne_iff] using hv
  let _ : Nonempty {i : Fin n // T.incidence (.inl i) = v} := ⟨⟨i,hi⟩⟩
  have hPos : 0 < Nat.card {i : Fin n // T.incidence (.inl i) = v} := Nat.card_pos
  have hCount := pantsIncidence_cusp_card_add_degree T.incidence T.trivalent
    T.edgeLabels T.noLoops v
  omega

end WP.V5.BoundaryRelabelProposal
