import Papers.WP.Proof.Local.GenuineCutModuli.PantsSpanningTreeCut
import Papers.WP.Proof.Local.GenuineCutModuli.PantsTreeBranchCuspCount

/-! An opened pants incidence remembers every signed edge. The graph of a
branch exchange is the literal deletion and addition of the named edge. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 620000

open Set Function

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.RandomGeometry.PlanarCut

variable {n r k : ℕ}

/-- The same pants graph data, read from its original cusp and half-side slots. -/
abbrev pantsCutOfIncidence (a : Incidence n r (Fin k)) : MulticurveCutData n r where
  components := k
  genus _ := 0
  cuspVertex i := a (.inl i)
  edgeVertex e := a (.inr e)

theorem edgeSet_pantsCutOfIncidence (a : Incidence n r (Fin k))
    (hNoLoops : ∀ j : Fin r, a (.inr (j,0)) ≠ a (.inr (j,1))) :
    (graph (pantsCutOfIncidence a)).edgeSet = range (edgePair (pantsCutOfIncidence a)) := by
  ext z
  induction z using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨_,e,⟨h₀,h₁⟩ | ⟨h₀,h₁⟩⟩
      · exact ⟨e, Sym2.eq_iff.mpr (Or.inl ⟨h₀,h₁⟩)⟩
      · exact ⟨e, Sym2.eq_iff.mpr (Or.inr ⟨h₁,h₀⟩)⟩
    · rintro ⟨e,h⟩
      have h' : s(a (.inr (e,0)),a (.inr (e,1))) = s(u,v) := h
      obtain ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ := Sym2.eq_iff.mp h'
      · exact ⟨fun he => hNoLoops e (h₀.trans (he.trans h₁.symm)),e,Or.inl ⟨h₀,h₁⟩⟩
      · exact ⟨fun he => hNoLoops e (h₀.trans (he.symm.trans h₁.symm)),e,Or.inr ⟨h₁,h₀⟩⟩

/-- The physical slot exchange moves one endpoint of the named branch
while retaining every other signed edge and all of the tree vertices. -/
theorem pants_tree_incidence_branch_swap
    (a : Incidence n r (Fin k)) (i : Fin n) (s : HalfEdge r)
    (hTree : (graph (pantsCutOfIncidence a)).IsTree)
    (hDistinct : Injective (edgePair (pantsCutOfIncidence a)))
    (hNoLoops : ∀ j : Fin r, a (.inr (j,0)) ≠ a (.inr (j,1)))
    (hCentral : (graph (pantsCutOfIncidence a)).Adj (a (.inl i)) (a (.inr s)))
    (hOther : a (.inl i) ≠ a (.inr (s.1,s.2.rev))) :
    let b := a ∘ Equiv.swap (Sum.inl i) (Sum.inr s)
    (graph (pantsCutOfIncidence b)).IsTree ∧
      Injective (edgePair (pantsCutOfIncidence b)) ∧
      (∀ j : Fin r, b (.inr (j,0)) ≠ b (.inr (j,1))) ∧
      (graph (pantsCutOfIncidence a)).deleteEdges
        {s(a (.inr s),a (.inr (s.1,s.2.rev)))} ≤ graph (pantsCutOfIncidence b) := by
  classical
  let u := a (.inl i)
  let v := a (.inr s)
  let w := a (.inr (s.1,s.2.rev))
  let b := a ∘ Equiv.swap (Sum.inl i) (Sum.inr s)
  let G : SimpleGraph (Fin k) := graph (pantsCutOfIncidence a)
  let B : SimpleGraph (Fin k) := graph (pantsCutOfIncidence b)
  let T : SimpleGraph (Fin k) := (G.deleteEdges {s(v,w)}) ⊔ SimpleGraph.edge u w
  have hSelected : b (.inr s) = u := by simp [b,u]
  have h01 (j : Fin r) : ((j,0) : HalfEdge r) ≠ (j,1) :=
    fun h => (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.snd h)
  have hKeep (e : HalfEdge r) (he : e ≠ s) : b (.inr e) = a (.inr e) := by
    have h₀ : (Sum.inr e : Slot n r) ≠ Sum.inl i := Sum.inr_ne_inl
    have h₁ : (Sum.inr e : Slot n r) ≠ Sum.inr s := fun h => he (Sum.inr.inj h)
    change a ((Equiv.swap (Sum.inl i) (Sum.inr s)) (Sum.inr e)) = _
    rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  have hvw : v ≠ w := by
    obtain ⟨e,j⟩ := s
    fin_cases j
    · exact hNoLoops e
    · exact (hNoLoops e).symm
  have hBranch : G.Adj v w := by
    refine ⟨hvw,s.1,?_⟩
    obtain ⟨e,j⟩ := s
    fin_cases j
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  have hNewNoLoops (j : Fin r) : b (.inr (j,0)) ≠ b (.inr (j,1)) := by
    by_cases h : j = s.1
    · subst j
      obtain ⟨e,j⟩ := s
      fin_cases j
      · change b (.inr (e,0)) ≠ b (.inr (e,1))
        have h0 : b (.inr (e,0)) = u := hSelected
        rw [h0,hKeep _ (h01 e).symm]
        exact hOther
      · change b (.inr (e,0)) ≠ b (.inr (e,1))
        have h1 : b (.inr (e,1)) = u := hSelected
        rw [hKeep _ (h01 e),h1]
        exact hOther.symm
    · rw [hKeep _ (fun he => h (congrArg Prod.fst he)),hKeep _ (fun he => h (congrArg Prod.fst he))]
      exact hNoLoops j
  have hOldPair : edgePair (pantsCutOfIncidence a) s.1 = s(v,w) := by
    obtain ⟨e,j⟩ := s
    fin_cases j
    · rfl
    · exact Sym2.eq_swap
  have hNewPair : edgePair (pantsCutOfIncidence b) s.1 = s(u,w) := by
    change s(b (.inr (s.1,0)),b (.inr (s.1,1))) = s(u,w)
    obtain ⟨e,j⟩ := s
    fin_cases j
    · change s(b (.inr (e,0)),b (.inr (e,1))) = s(u,w)
      have h0 : b (.inr (e,0)) = u := hSelected
      rw [h0,hKeep _ (h01 e).symm]
      rfl
    · change s(b (.inr (e,0)),b (.inr (e,1))) = s(u,w)
      have h1 : b (.inr (e,1)) = u := hSelected
      rw [hKeep _ (h01 e),h1]
      exact Sym2.eq_swap
  have hKeepPair (j : Fin r) (h : j ≠ s.1) :
      edgePair (pantsCutOfIncidence b) j = edgePair (pantsCutOfIncidence a) j := by
    change s(b (.inr (j,0)),b (.inr (j,1))) = s(a (.inr (j,0)),a (.inr (j,1)))
    rw [hKeep _ (fun he => h (congrArg Prod.fst he)),hKeep _ (fun he => h (congrArg Prod.fst he))]
  have hOldRange : G.edgeSet = range (edgePair (pantsCutOfIncidence a)) :=
    edgeSet_pantsCutOfIncidence a hNoLoops
  have hNewRange : B.edgeSet = range (edgePair (pantsCutOfIncidence b)) :=
    edgeSet_pantsCutOfIncidence b hNewNoLoops
  have hUW : u ≠ w := hOther
  have hEdges : B.edgeSet = T.edgeSet := by
    rw [hNewRange]
    change range (edgePair (pantsCutOfIncidence b)) =
      ((G.deleteEdges {s(v,w)}) ⊔ SimpleGraph.edge u w).edgeSet
    rw [SimpleGraph.edgeSet_sup,SimpleGraph.edgeSet_deleteEdges,
      SimpleGraph.edgeSet_edge_of_ne hUW,hOldRange]
    ext p
    constructor
    · rintro ⟨j,rfl⟩
      by_cases h : j = s.1
      · subst j
        exact Or.inr (mem_singleton_iff.mpr hNewPair)
      · left
        rw [hKeepPair j h]
        refine ⟨mem_range_self _,?_⟩
        rw [mem_singleton_iff,← hOldPair]
        exact fun e => h (hDistinct e)
    · rintro (⟨⟨j,rfl⟩,h⟩ | h)
      · have hj : j ≠ s.1 := by
          intro e
          subst j
          exact h (mem_singleton_iff.mpr hOldPair)
        exact ⟨j,hKeepPair j hj⟩
      · rw [mem_singleton_iff] at h
        exact ⟨s.1,hNewPair.trans h.symm⟩
  have hEq : B = T := SimpleGraph.edgeSet_injective hEdges
  have hNewTree : B.IsTree := hEq.symm ▸ move_pants_tree_branch hTree hCentral hBranch hOther
  have hCard : Nat.card (range (edgePair (pantsCutOfIncidence b))) = r := by
    have hT : G.IsTree := hTree
    have hG : Nat.card G.edgeSet + 1 = k := by
      simpa only [Nat.card_fin] using ((SimpleGraph.isTree_iff_connected_and_card).mp hT).2
    have hB : Nat.card B.edgeSet + 1 = k := by
      simpa only [Nat.card_fin] using ((SimpleGraph.isTree_iff_connected_and_card).mp hNewTree).2
    have hR : r = Nat.card (range (edgePair (pantsCutOfIncidence a))) := by
      simpa only [Nat.card_fin] using
        Nat.card_congr (Equiv.ofInjective (edgePair (pantsCutOfIncidence a)) hDistinct)
    rw [← hNewRange]
    rw [hOldRange,← hR] at hG
    omega
  let Lift (j : Fin r) : range (edgePair (pantsCutOfIncidence b)) :=
    ⟨edgePair (pantsCutOfIncidence b) j,mem_range_self _⟩
  have hSurj : Surjective Lift := by
    rintro ⟨_,⟨j,rfl⟩⟩
    exact ⟨j,rfl⟩
  let : Fintype (range (edgePair (pantsCutOfIncidence b))) := Fintype.ofFinite _
  have hI : Injective Lift :=
    (Fintype.bijective_iff_surjective_and_card Lift).mpr
      ⟨hSurj, by simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using hCard.symm⟩ |>.1
  have hKeepEdges : G.deleteEdges {s(v,w)} ≤ B := by
    rw [hEq]
    exact le_sup_left
  exact ⟨hNewTree,fun _ _ h => hI (Subtype.ext h),hNewNoLoops,hKeepEdges⟩

end WP.V5.BoundaryRelabelProposal
