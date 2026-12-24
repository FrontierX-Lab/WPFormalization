import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedTreeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.NatCard

/-! The recovered diagonal graph contains exactly the original
vertices other than the newly chosen point and is an actual tree. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open SimpleGraph

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)

local notation "DD" => RepointedDescendingDart c r
local notation "Flip" => c.repointedDiagonalFlip p r
local notation "G" => c.contour.successorGraph

abbrev RepointedOldVertex := {x : Option V // x ≠ r}

private theorem high_ne_point (d : DD) : c.dartVertex d.val ≠ r := by
  intro h
  have he := d.property
  rw [repointedDescends,h,SimpleGraph.dist_self] at he
  omega

def repointedOldVertex (d : DD) : RepointedOldVertex r := ⟨c.dartVertex d.val,high_ne_point c r d⟩

/-- The actual red tree uses the recovered diagonal edges and omits the
new distinguished point and its remaining original black edge. -/
def repointedDiagonalGraph (root : DD) : SimpleGraph (RepointedOldVertex r) :=
  (repointedDiagonalRootGraph c p r root).induce {r}ᶜ

private theorem repointedDiagonalRootGraph_adj_point (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (x : Option V) :
    (repointedDiagonalRootGraph c p r root).Adj r x ↔ x = c.dartVertex root.val := by
  change r ≠ x ∧
    (((∃ d : DD, r = c.dartVertex d.val ∧ x = c.dartVertex (Flip d).val) ∨
      (r = c.dartVertex root.val ∧ x = c.dartVertex (dartFlip root.val))) ∨
      ((∃ d : DD, x = c.dartVertex d.val ∧ r = c.dartVertex (Flip d).val) ∨
      (x = c.dartVertex root.val ∧ r = c.dartVertex (dartFlip root.val)))) ↔ _
  refine ⟨?_,?_⟩
  · rintro ⟨_,(⟨d,h,_⟩ | ⟨h,_⟩) | (⟨d,_,h⟩ | ⟨h,_⟩)⟩
    · exact (high_ne_point c r d h.symm).elim
    · exact (high_ne_point c r root h.symm).elim
    · exact (high_ne_point c r (Flip d) h.symm).elim
    · exact h
  · rintro rfl
    exact ⟨(high_ne_point c r root).symm,Or.inr (Or.inr ⟨rfl,hRoot.symm⟩)⟩

private theorem repointedDiagonalGraph_connected (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) :
    (repointedDiagonalGraph c p r root).Connected := by
  classical
  have : Finite V := Finite.of_surjective c.vertex c.visits
  let Q := repointedDiagonalRootGraph c p r root
  let := Fintype.ofFinite (Q.neighborSet r)
  have hDeg : Q.degree r = 1 := degree_eq_one_iff_existsUnique_adj.mpr
    ⟨c.dartVertex root.val,(repointedDiagonalRootGraph_adj_point c p r root hRoot _).mpr rfl,
      fun x hx => (repointedDiagonalRootGraph_adj_point c p r root hRoot x).mp hx⟩
  exact Connected.induce_compl_singleton_of_degree_eq_one
    (c.repointedDiagonalRootGraph_connected p r m hN hV root hRoot) hDeg

/-- Each original black edge has one decreasing orientation at the
new point. Its original edge index is retained. -/
def repointedDescendingDartEquivRank : DD ≃ Fin n := by
  classical
  refine Equiv.ofBijective (fun d => d.val.1) ⟨?_,?_⟩
  · rintro ⟨⟨i,b⟩,hi⟩ ⟨⟨j,a⟩,hj⟩ he
    change i = j at he
    subst j
    cases a <;> cases b
    · rfl
    · change (G).dist (c.dartVertex (i,false)) r + 1 = (G).dist (c.dartVertex (i,true)) r at hi
      change (G).dist (c.dartVertex (i,true)) r + 1 = (G).dist (c.dartVertex (i,false)) r at hj
      omega
    · change (G).dist (c.dartVertex (i,true)) r + 1 = (G).dist (c.dartVertex (i,false)) r at hi
      change (G).dist (c.dartVertex (i,false)) r + 1 = (G).dist (c.dartVertex (i,true)) r at hj
      omega
    · rfl
  · intro i
    have h := c.repointed_distance_step r _ _
      ((c.adjacent_iff_exists_dart _ _).mpr ⟨(i,false),rfl,rfl⟩)
    rcases h with h | h
    · exact ⟨⟨(i,false),h⟩,rfl⟩
    · exact ⟨⟨(i,true),h⟩,rfl⟩

private theorem diagonal_involution (d : DD) : Flip (Flip d) = d := by
  exact (Flip).left_inv d

private abbrev DiagonalRep :=
  {d : DD // repointedDescendingDartEquivRank c r d <
    repointedDescendingDartEquivRank c r (Flip d)}

private theorem diagonalRep_opposite_lt (d : DD)
    (h : ¬ repointedDescendingDartEquivRank c r d <
      repointedDescendingDartEquivRank c r (Flip d)) :
    repointedDescendingDartEquivRank c r (Flip d) <
      repointedDescendingDartEquivRank c r (Flip (Flip d)) := by
  rw [diagonal_involution c p r]
  exact lt_of_le_of_ne (le_of_not_gt h)
    (fun he => (c.repointedDiagonalFlip_spec p r d).1 ((repointedDescendingDartEquivRank c r).injective he))

private def diagonalRepEquiv : DD ≃ (DiagonalRep c p r × Bool) := by
  classical
  exact {
    toFun := fun d => if h : repointedDescendingDartEquivRank c r d <
      repointedDescendingDartEquivRank c r (Flip d) then (⟨d,h⟩,false) else
      (⟨Flip d,diagonalRep_opposite_lt c p r d h⟩,true)
    invFun := fun a => if a.2 then Flip a.1.val else a.1.val
    left_inv := by
      intro d
      by_cases h : repointedDescendingDartEquivRank c r d <
          repointedDescendingDartEquivRank c r (Flip d)
      · simp [h]
      · simpa [h] using diagonal_involution c p r d
    right_inv := by
      rintro ⟨⟨d,hd⟩,b⟩
      cases b
      · simp [hd]
      · have h : ¬ repointedDescendingDartEquivRank c r (Flip d) <
            repointedDescendingDartEquivRank c r (Flip (Flip d)) := by
          rw [diagonal_involution c p r]
          exact not_lt_of_gt hd
        simpa [h] using diagonal_involution c p r d }

private def diagonalRepEdge (d : DiagonalRep c p r) : Sym2 (RepointedOldVertex r) :=
  s(repointedOldVertex c r d.val,repointedOldVertex c r (Flip d.val))

private theorem repointedDiagonalGraph_edge_covers (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r)
    (e : (repointedDiagonalGraph c p r root).edgeSet) :
    ∃ d : DiagonalRep c p r, diagonalRepEdge c p r d = e.val := by
  classical
  rcases e with ⟨e,he⟩
  revert he
  refine Sym2.inductionOn e fun a b he => ?_
  change a.val ≠ b.val ∧
    (((∃ d : DD, a.val = c.dartVertex d.val ∧ b.val = c.dartVertex (Flip d).val) ∨
      (a.val = c.dartVertex root.val ∧ b.val = c.dartVertex (dartFlip root.val))) ∨
      ((∃ d : DD, b.val = c.dartVertex d.val ∧ a.val = c.dartVertex (Flip d).val) ∨
      (b.val = c.dartVertex root.val ∧ a.val = c.dartVertex (dartFlip root.val)))) at he
  have hh (x y : RepointedOldVertex r) (d : DD) (hx : x.val = c.dartVertex d.val)
      (hy : y.val = c.dartVertex (Flip d).val) :
      ∃ d' : DiagonalRep c p r, diagonalRepEdge c p r d' = s(x,y) := by
    have hx' : repointedOldVertex c r d = x := Subtype.ext hx.symm
    have hy' : repointedOldVertex c r (Flip d) = y := Subtype.ext hy.symm
    by_cases h : repointedDescendingDartEquivRank c r d <
        repointedDescendingDartEquivRank c r (Flip d)
    · exact ⟨⟨d,h⟩,by simp only [diagonalRepEdge,hx',hy']⟩
    · refine ⟨⟨Flip d,diagonalRep_opposite_lt c p r d h⟩,?_⟩
      rw [diagonalRepEdge,diagonal_involution c p r,hx',hy',Sym2.eq_swap]
  rcases he with ⟨_,(⟨d,ha,hb⟩ | ⟨_,hb⟩) | (⟨d,hb,ha⟩ | ⟨_,ha⟩)⟩
  · exact hh a b d ha hb
  · exact (b.property (hb.trans hRoot)).elim
  · obtain ⟨e,he⟩ := hh b a d hb ha
    exact ⟨e,he.trans Sym2.eq_swap⟩
  · exact (a.property (ha.trans hRoot)).elim

include c in
private theorem oldVertex_card (m : ℕ) (hV : Nat.card V = m+1) :
    Nat.card (RepointedOldVertex r) = m+1 := by
  classical
  have : Finite V := Finite.of_surjective c.vertex c.visits
  let := Fintype.ofFinite V
  have he : Fintype.card (Option V) = m + 2 := by
    rw [←Nat.card_eq_fintype_card]
    rw [Finite.card_option,hV]
  have hr : Fintype.card {v : Option V // v = r} = 1 := by simp
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {v : Option V // ¬ v = r} = m+1
  rw [Fintype.card_subtype_compl (fun v : Option V => v = r),he,hr]
  omega

/-- The literal recovered red diagonal graph is connected, has one
edge per original quadrangle, and is a tree. -/
theorem repointedDiagonalGraph_isTree (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r)
    (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1) :
    (repointedDiagonalGraph c p r root).IsTree := by
  classical
  have : Finite V := Finite.of_surjective c.vertex c.visits
  let H := repointedDiagonalGraph c p r root
  have hC : H.Connected := repointedDiagonalGraph_connected c p r root hRoot m hN hV
  have hCard := oldVertex_card c r m hV
  have hLower := hC.card_vert_le_card_edgeSet_add_one
  choose f hf using repointedDiagonalGraph_edge_covers c p r root hRoot
  have hLe : Nat.card H.edgeSet ≤ Nat.card (DiagonalRep c p r) := Nat.card_le_card_of_injective f (by
    intro a b h
    apply Subtype.ext
    rw [←hf a,←hf b,h])
  have hRep := Nat.card_congr (diagonalRepEquiv c p r)
  have hRank := Nat.card_congr (repointedDescendingDartEquivRank c r)
  have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  rw [Nat.card_prod,hBool] at hRep
  have hFin : Nat.card (Fin n) = n := by simp
  rw [hFin] at hRank
  change H.IsTree
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  exact ⟨hC,by omega⟩


private theorem diagonalRep_card (m : ℕ) (hN : n = 2*m) :
    Nat.card (DiagonalRep c p r) = m := by
  have hRep := Nat.card_congr (diagonalRepEquiv c p r)
  have hRank := Nat.card_congr (repointedDescendingDartEquivRank c r)
  have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  have hFin : Nat.card (Fin n) = n := by simp
  rw [Nat.card_prod,hBool] at hRep
  rw [hFin] at hRank
  omega

private theorem diagonalRepEdge_bijective (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) :
    Function.Injective (diagonalRepEdge c p r) ∧
      ∀ d : DiagonalRep c p r, diagonalRepEdge c p r d ∈
        (repointedDiagonalGraph c p r root).edgeSet := by
  classical
  have : Finite V := Finite.of_surjective c.vertex c.visits
  let H := repointedDiagonalGraph c p r root
  have hT : H.Connected ∧ Nat.card H.edgeSet + 1 = Nat.card (RepointedOldVertex r) :=
    SimpleGraph.isTree_iff_connected_and_card.mp
    (c.repointedDiagonalGraph_isTree p r root hRoot m hN hV)
  have hVertices := oldVertex_card c r m hV
  have hRep := diagonalRep_card c p r m hN
  have hCards : Nat.card H.edgeSet = Nat.card (DiagonalRep c p r) := by
    have hEdges := hT.2
    omega
  choose f hf using repointedDiagonalGraph_edge_covers c p r root hRoot
  have hInj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [←hf a,←hf b,h]
  have hSurj := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hInj,hCards⟩).2
  constructor
  · intro a b he
    obtain ⟨x,rfl⟩ := hSurj a
    obtain ⟨y,rfl⟩ := hSurj b
    rw [hf x,hf y] at he
    exact congrArg f (Subtype.ext he)
  · intro d
    obtain ⟨e,rfl⟩ := hSurj d
    rw [hf e]
    exact e.property

private def redEdge (d : DD) : Sym2 (RepointedOldVertex r) :=
  s(repointedOldVertex c r d,repointedOldVertex c r (Flip d))

private theorem canonicalRedRep_edge (d : DD) :
    diagonalRepEdge c p r ((diagonalRepEquiv c p r) d).1 = redEdge c p r d := by
  classical
  by_cases h : repointedDescendingDartEquivRank c r d <
        repointedDescendingDartEquivRank c r (Flip d)
  · simp [diagonalRepEquiv,h,diagonalRepEdge,redEdge]
  · simp [diagonalRepEquiv,h,diagonalRepEdge,redEdge,diagonal_involution c p r d,Sym2.eq_swap]

/-- No recovered red edges are lost to loops or parallel identifications
in the simple graph of the actual reconstructed tree. -/
theorem repointedDiagonal_mem_edgeSet (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) (d : DD) :
    s(repointedOldVertex c r d,repointedOldVertex c r (Flip d)) ∈
      (repointedDiagonalGraph c p r root).edgeSet := by
  change redEdge c p r d ∈ _
  rw [←canonicalRedRep_edge c p r d]
  exact (diagonalRepEdge_bijective c p r root hRoot m hN hV).2 _

/-- Two red darts represent the same original recovered unordered edge
exactly when they are the two specified orientations of that edge. -/
theorem repointedDiagonal_same_edge_iff (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) (a b : DD) :
    s(repointedOldVertex c r a,repointedOldVertex c r (Flip a)) =
      s(repointedOldVertex c r b,repointedOldVertex c r (Flip b)) ↔
        a = b ∨ a = Flip b := by
  classical
  constructor
  · intro h
    let E := diagonalRepEquiv c p r
    have hRep : (E a).1 = (E b).1 := (diagonalRepEdge_bijective c p r root hRoot m hN hV).1 (by
      rw [canonicalRedRep_edge,canonicalRedRep_edge]
      exact h)
    have ha : a = (E a).1.val ∨ a = Flip (E a).1.val := by
      have hh := E.symm_apply_apply a
      change (if (E a).2 then Flip (E a).1.val else (E a).1.val) = a at hh
      split at hh
      · exact Or.inr hh.symm
      · exact Or.inl hh.symm
    have hb : b = (E b).1.val ∨ b = Flip (E b).1.val := by
      have hh := E.symm_apply_apply b
      change (if (E b).2 then Flip (E b).1.val else (E b).1.val) = b at hh
      split at hh
      · exact Or.inr hh.symm
      · exact Or.inl hh.symm
    rw [hRep] at ha
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (ha.trans hb.symm)
    · exact Or.inr (by rw [hb,diagonal_involution c p r]; exact ha)
    · exact Or.inr (by rw [hb]; exact ha)
    · exact Or.inl (ha.trans hb.symm)
  · rintro (rfl | rfl)
    · rfl
    · rw [diagonal_involution c p r,Sym2.eq_swap]


/-- The ordinary adjacency of the reconstructed red tree is exactly
the endpoint incidence of its genuine diagonal darts. -/
theorem repointedDiagonalGraph_adj_iff_exists_dart (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) (x y : RepointedOldVertex r) :
    (repointedDiagonalGraph c p r root).Adj x y ↔
      ∃ d : DD, repointedOldVertex c r d = x ∧ repointedOldVertex c r (Flip d) = y := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := repointedDiagonalGraph_edge_covers c p r root hRoot ⟨s(x,y),h⟩
    have he : s(repointedOldVertex c r i.val,repointedOldVertex c r (Flip i.val)) = s(x,y) := hi
    rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact ⟨i.val,hx,hy⟩
    · exact ⟨Flip i.val,hx,by rw [diagonal_involution c p r]; exact hy⟩
  · rintro ⟨i,rfl,rfl⟩
    exact c.repointedDiagonal_mem_edgeSet p r root hRoot m hN hV i

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
