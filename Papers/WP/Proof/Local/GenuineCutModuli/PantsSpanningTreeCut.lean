import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PantsGraphCuspSlides
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph

/-! Cutting the complementary cuffs of a labelled spanning tree retains
the original pants vertices and turns the remaining cuff halves into
paired labelled leaves. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000

open Set Function
open scoped BigOperators

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.RandomGeometry.PlanarCut

variable {n r : ℕ} (D : MulticurveCutData n r)
  (T : SimpleGraph (Fin D.components))
  (label : T.edgeSet → Fin r)

local instance treeEdgeFintype : Fintype T.edgeSet := Fintype.ofFinite _

/-- Each cuff outside the tree contributes its individual signed half-side. -/
abbrev PantsTreeCutLeaves := Fin n ⊕ ({e : Fin r // e ∉ range label} × Fin 2)

local notation "Leaves" => PantsTreeCutLeaves D T label
local notation "ntree" => Fintype.card (Leaves)
local notation "rtree" => Fintype.card T.edgeSet

local notation "leafOrder" => (Fintype.equivFin (Leaves)).symm
local notation "edgeOrder" => (Fintype.equivFin T.edgeSet).symm

/-- Literal original slot of each boundary mark or retained half-edge
after opening the complement of the chosen spanning tree. -/
def pantsTreeCutSlot : Slot ntree rtree → Slot n r
  | .inl i => match leafOrder i with
    | .inl j => .inl j
    | .inr e => .inr (e.1.val,e.2)
  | .inr e => .inr (label (edgeOrder e.1),e.2)

private theorem pantsTreeCutSlot_injective (hLabel : Injective label) :
    Injective (pantsTreeCutSlot D T label) := by
  classical
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl
      apply (leafOrder).injective
      change (match leafOrder i with
        | .inl j => Sum.inl j
        | .inr e => Sum.inr (e.1.val,e.2)) =
        (match leafOrder j with
        | .inl j => Sum.inl j
        | .inr e => Sum.inr (e.1.val,e.2)) at h
      rcases hi : leafOrder i with li | li <;> rcases hj : leafOrder j with lj | lj
      · simp only [hi,hj] at h
        exact congrArg Sum.inl (Sum.inl.inj h)
      · simp [hi,hj] at h
      · simp [hi,hj] at h
      · simp only [hi,hj] at h
        have he := Sum.inr.inj h
        exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun p : Fin r × Fin 2 => p.2) he))
    | inr j =>
      rcases hi : leafOrder i with li | li
      · simp [pantsTreeCutSlot,hi] at h
      · have he := Sum.inr.inj (by simpa only [pantsTreeCutSlot,hi] using h)
        exact (li.1.property ⟨edgeOrder j.1,(congrArg Prod.fst he).symm⟩).elim
  | inr i =>
    cases j with
    | inl j =>
      rcases hj : leafOrder j with lj | lj
      · simp [pantsTreeCutSlot,hj] at h
      · have he := Sum.inr.inj (by simpa only [pantsTreeCutSlot,hj] using h)
        exact (lj.1.property ⟨edgeOrder i.1,congrArg Prod.fst he⟩).elim
    | inr j =>
      have he := Sum.inr.inj h
      exact congrArg Sum.inr (Prod.ext ((edgeOrder).injective (hLabel (congrArg Prod.fst he)))
        (congrArg (fun p : Fin r × Fin 2 => p.2) he))

private theorem pantsTreeCutSlot_surjective : Surjective (pantsTreeCutSlot D T label) := by
  classical
  rintro (i | ⟨e,j⟩)
  · refine ⟨.inl ((leafOrder).symm (.inl i)),?_⟩
    simp [pantsTreeCutSlot]
  · by_cases he : e ∈ range label
    · obtain ⟨e₀,rfl⟩ := he
      refine ⟨.inr ((edgeOrder).symm e₀,j),?_⟩
      simp [pantsTreeCutSlot]
    · refine ⟨.inl ((leafOrder).symm (.inr (⟨e,he⟩,j))),?_⟩
      simp [pantsTreeCutSlot]

/-- All original cusp and half-edge slots have one and only one image in
the cut tree. Paired artificial leaves keep both their original cuff and sign. -/
def pantsTreeCutSlotEquiv (hLabel : Injective label) : Slot ntree rtree ≃ Slot n r :=
  Equiv.ofBijective (pantsTreeCutSlot D T label)
    ⟨pantsTreeCutSlot_injective D T label hLabel,pantsTreeCutSlot_surjective D T label⟩

/-- The original pants incidence after cutting every cuff outside the tree. -/
def pantsTreeCut : MulticurveCutData ntree rtree where
  components := D.components
  genus := D.genus
  cuspVertex i := multicurveIncidence D (pantsTreeCutSlot D T label (.inl i))
  edgeVertex e := D.edgeVertex (label (edgeOrder e.1),e.2)

theorem pantsTreeCut_incidence (s : Slot ntree rtree) :
    multicurveIncidence (pantsTreeCut D T label) s = multicurveIncidence D (pantsTreeCutSlot D T label s) := by
  cases s <;> rfl

private def originalBoundarySubtypeEquiv {n r : ℕ} (C : MulticurveCutData n r)
    (c : Fin C.components) : C.Boundary c ≃ {s : Slot n r // multicurveIncidence C s = c} where
  toFun
    | .inl j => ⟨.inl j.val,j.property⟩
    | .inr e => ⟨.inr e.val,e.property⟩
  invFun
    | ⟨.inl j,h⟩ => .inl ⟨j,h⟩
    | ⟨.inr e,h⟩ => .inr ⟨e,h⟩
  left_inv := by rintro (j | e) <;> rfl
  right_inv := by rintro ⟨j | e,h⟩ <;> rfl

/-- Opening the complement only changes whether a slot is read as a
boundary label or a half-edge. Every original pants vertex stays trivalent. -/
theorem pantsTreeCut_boundaryCount
    (hLabel : Injective label) (c : Fin D.components) :
    (pantsTreeCut D T label).boundaryCount c = D.boundaryCount c := by
  let E := pantsTreeCutSlotEquiv D T label hLabel
  have hInc (s : Slot ntree rtree) :
      multicurveIncidence (pantsTreeCut D T label) s = c ↔ multicurveIncidence D (E s) = c := by
    change multicurveIncidence (pantsTreeCut D T label) s = c ↔
      multicurveIncidence D (pantsTreeCutSlot D T label s) = c
    rw [pantsTreeCut_incidence]
    rfl
  let F := @Equiv.subtypeEquiv _ _
    (fun s => multicurveIncidence (pantsTreeCut D T label) s = c)
    (fun s => multicurveIncidence D s = c) E hInc
  exact Fintype.card_congr ((originalBoundarySubtypeEquiv (pantsTreeCut D T label) c).trans
    (F.trans (originalBoundarySubtypeEquiv D c).symm))

/-- The dual simple graph of the opened diagram is literally the selected
tree, with the original named edge at each selected pair of vertices. -/
theorem pantsTreeCut_graph
    (hLabel : ∀ e, edgePair D (label e) = e.val) :
    graph (pantsTreeCut D T label) = T := by
  apply SimpleGraph.ext
  funext u v
  change Fin D.components at u v
  apply propext
  constructor
  · rintro ⟨_,i,hEnds⟩
    apply T.mem_edgeSet.mp
    have he := (edgeOrder i).property
    rw [← hLabel (edgeOrder i)] at he
    rcases hEnds with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · change D.edgeVertex (label (edgeOrder i),0) = u at h₁
      change D.edgeVertex (label (edgeOrder i),1) = v at h₂
      simpa only [edgePair,h₁,h₂] using he
    · change D.edgeVertex (label (edgeOrder i),1) = u at h₁
      change D.edgeVertex (label (edgeOrder i),0) = v at h₂
      simpa only [edgePair,h₁,h₂,Sym2.eq_swap] using he
  · intro h
    let e : T.edgeSet := ⟨s(u,v),T.mem_edgeSet.mpr h⟩
    let i := (edgeOrder).symm e
    have hEq := hLabel e
    change s(D.edgeVertex (label e,0),D.edgeVertex (label e,1)) = s(u,v) at hEq
    refine ⟨h.ne,i,?_⟩
    have hi : edgeOrder i = e := (edgeOrder).apply_symm_apply e
    change (D.edgeVertex (label (edgeOrder i),0) = u ∧
      D.edgeVertex (label (edgeOrder i),1) = v) ∨
      (D.edgeVertex (label (edgeOrder i),1) = u ∧ D.edgeVertex (label (edgeOrder i),0) = v)
    rw [hi]
    exact (Sym2.eq_iff.mp hEq).imp id (fun h => ⟨h.2,h.1⟩)

/-- Opening the non-tree cuffs leaves a connected cut diagram. -/
theorem pantsTreeCut_connected
    (hT : T.IsTree) (hLabel : ∀ e, edgePair D (label e) = e.val) :
    (pantsTreeCut D T label).ConnectedWithin Finset.univ := by
  obtain ⟨root⟩ := hT.connected.nonempty
  refine ⟨⟨root, Finset.mem_univ _⟩,fun a _ b _ => ?_⟩
  have h : (graph (pantsTreeCut D T label)).Reachable a b :=
    (pantsTreeCut_graph D T label hLabel).symm ▸ hT.connected.preconnected a b
  have h' := (SimpleGraph.reachable_iff_reflTransGen a b).mp h
  exact Relation.ReflTransGen.mono
    (fun _ _ hStep => ⟨Finset.mem_univ _,Finset.mem_univ _,hStep.2⟩) a b h'

/-- A genus-`g` trivalent pants diagram opens into a tree with exactly
`n + 2*g` individually labelled leaves. -/
theorem pantsTreeCut_leafCount {g : ℕ}
    (hT : T.IsTree) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hGenus : ∀ c, D.genus c = 0) (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    Nat.card (PantsTreeCutLeaves D T label) = n + 2 * g := by
  classical
  let C := {e : Fin r // e ∉ range label}
  have hInj : Injective label := by
    intro e₁ e₂ he
    exact Subtype.ext ((hLabel e₁).symm.trans ((congrArg (edgePair D) he).trans (hLabel e₂)))
  have hEdges : Nat.card T.edgeSet + 1 = D.components := by
    simpa only [Nat.card_fin] using ((SimpleGraph.isTree_iff_connected_and_card).mp hT).2
  let : DecidablePred (· ∈ range label) := fun _ => Classical.propDecidable _
  let e : T.edgeSet ⊕ C ≃ Fin r :=
    ((Equiv.ofInjective label hInj).sumCongr (Equiv.refl C)).trans (Equiv.sumCompl (range label))
  have hCounts := Nat.card_congr e
  rw [Nat.card_sum,Nat.card_fin] at hCounts
  have hSum : (∑ c, D.genus c) = 0 := by simp [hGenus]
  have hComp : Nat.card C = g := by omega
  change Nat.card (Fin n ⊕ (C × Fin 2)) = _
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fin,Nat.card_fin,hComp]
  omega

/-- One A-move exchanges an external slot on each shore of the named
central cuff. Every original cusp or other half-side can be a slot. -/
def pantsGraphAMove {n r : ℕ} {V : Type*} (a b : Incidence n r V) : Prop :=
  ∃ (e : HalfEdge r) (p q : Slot n r),
    let e' : HalfEdge r := (e.1,e.2.rev)
    a (.inr e) ≠ a (.inr e') ∧ a p = a (.inr e) ∧ a q = a (.inr e') ∧
      p ≠ .inr e ∧ q ≠ .inr e' ∧ b = a ∘ Equiv.swap p q

/-- The exact original cusp and signed half-edge incidence after regluing
the paired artificial leaves of the opened diagram. -/
def regluePantsTreeIncidence (hLabel : Injective label)
    (a : Incidence ntree rtree (Fin D.components)) : Incidence n r (Fin D.components) :=
  a ∘ (pantsTreeCutSlotEquiv D T label hLabel).symm

/-- Opening and immediately regluing the named complementary cuffs
recovers every original incidence in its literal order. -/
theorem reglue_original_pants_tree_incidence (hLabel : Injective label) :
    regluePantsTreeIncidence D T label hLabel (multicurveIncidence (pantsTreeCut D T label)) =
      multicurveIncidence D := by
  funext e
  unfold regluePantsTreeIncidence
  rw [Function.comp_apply,pantsTreeCut_incidence]
  exact congrArg (multicurveIncidence D)
    ((pantsTreeCutSlotEquiv D T label hLabel).apply_symm_apply e)

private theorem swap_comp_symm_of_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (x y : α) :
    (Equiv.swap x y : α ≃ α) ∘ e.symm =
      e.symm ∘ (Equiv.swap (e x) (e y) : β ≃ β) := by
  classical
  funext z
  by_cases hx : z = e x
  · subst z
    simp
  · by_cases hy : z = e y
    · subst z
      simp
    · have hx' : e.symm z ≠ x := fun h => hx (by rw [← h,e.apply_symm_apply])
      have hy' : e.symm z ≠ y := fun h => hy (by rw [← h,e.apply_symm_apply])
      simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hx' hy',
        Equiv.swap_apply_of_ne_of_ne hx hy]

/-- Each cusp-side move on the opened tree is an A-move of the original
diagram with both central half-sides and the moved external slots named. -/
theorem regluePantsTreeIncidence_cuspSlide (hLabel : Injective label)
    {a b : Incidence ntree rtree (Fin D.components)} (h : cuspSlide a b) :
    pantsGraphAMove (regluePantsTreeIncidence D T label hLabel a)
      (regluePantsTreeIncidence D T label hLabel b) := by
  classical
  obtain ⟨i,e,s,hLeft,hNe,hRight,hPreserve,hSwap⟩ := h
  let F := pantsTreeCutSlotEquiv D T label hLabel
  let e₀ : HalfEdge r := (label (edgeOrder e.1),e.2)
  have hF : F (.inr e) = .inr e₀ := rfl
  have hF' : F (.inr (e.1,e.2.rev)) = .inr (e₀.1,e₀.2.rev) := rfl
  have ha (x : Slot ntree rtree) : regluePantsTreeIncidence D T label hLabel a (F x) = a x := by
    change a (F.symm (F x)) = a x
    rw [F.symm_apply_apply]
  refine ⟨e₀,F (.inl i),F s,?_⟩
  dsimp only
  rw [← hF,← hF']
  simp only [ha]
  refine ⟨fun h => hNe (hLeft.trans h),hLeft,hRight,?_ ,?_ ,?_⟩
  · exact F.injective.ne (by simp)
  · exact F.injective.ne hPreserve
  · subst b
    change (a ∘ (Equiv.swap (.inl i) s : Slot ntree rtree ≃ Slot ntree rtree)) ∘ F.symm =
      (a ∘ F.symm) ∘ (Equiv.swap (F (.inl i)) (F s) : Slot n r ≃ Slot n r)
    simp only [Function.comp_assoc,swap_comp_symm_of_equiv]

/-- An entire finite cusp-slide chain on the tree opens to a finite chain
of original A-moves after regluing all paired artificial leaves. -/
theorem regluePantsTreeIncidence_cuspSlides (hLabel : Injective label)
    {a b : Incidence ntree rtree (Fin D.components)}
    (h : Relation.ReflTransGen cuspSlide a b) :
    Relation.ReflTransGen pantsGraphAMove (regluePantsTreeIncidence D T label hLabel a)
      (regluePantsTreeIncidence D T label hLabel b) := by
  induction h with
  | refl => exact .refl
  | tail _ hMove ih => exact ih.tail (regluePantsTreeIncidence_cuspSlide D T label hLabel hMove)

/-- Moving one branch of a tree across an adjacent edge retains a tree.
The two actual signed slots can therefore be exchanged while keeping the
opened pants incidence connected and acyclic. -/
theorem move_pants_tree_branch {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) :
    ((G.deleteEdges {s(v,w)}) ⊔ SimpleGraph.edge u w).IsTree := by
  classical
  let H := G.deleteEdges {s(v,w)}
  let K := H ⊔ SimpleGraph.edge u w
  have hUV : H.Adj u v := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨huv,?_⟩
    rw [Set.mem_singleton_iff]
    intro h
    obtain ⟨he,_⟩ | ⟨he,_⟩ := Sym2.eq_iff.mp h
    · exact huv.ne he
    · exact huw he
  have hHK : H ≤ K := le_sup_left
  have hWK : SimpleGraph.edge u w ≤ K := le_sup_right
  have hUW : K.Adj u w := hWK ((SimpleGraph.edge_adj u w u w).mpr ⟨Or.inl ⟨rfl,rfl⟩,huw⟩)
  have hNo : ¬ H.Reachable v w :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.2) hvw
  have hNo' : ¬ H.Reachable u w := fun h => hNo (hUV.symm.reachable.trans h)
  have hAcyclic : K.IsAcyclic :=
    SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hNo'
      (SimpleGraph.IsAcyclic.anti (G.deleteEdges_le {s(v,w)}) hG.2)
  have hPreserve {a b : V} (h : G.Adj a b) : K.Reachable a b := by
    by_cases hEdge : s(a,b) = s(v,w)
    · have hMoved : K.Reachable v w :=
        (SimpleGraph.Adj.reachable (G := K) (hHK hUV.symm)).trans hUW.reachable
      obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := Sym2.eq_iff.mp hEdge
      · exact hMoved
      · exact hMoved.symm
    · exact SimpleGraph.Adj.reachable (G := K)
        (hHK (SimpleGraph.deleteEdges_adj.mpr ⟨h,by simpa only [Set.mem_singleton_iff]⟩))
  have := hG.1.nonempty
  refine ⟨⟨fun a b => ?_⟩,hAcyclic⟩
  have h := hG.1.preconnected a b
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail _ hadj ih => exact ih.trans (hPreserve hadj)

end WP.V5.BoundaryRelabelProposal
