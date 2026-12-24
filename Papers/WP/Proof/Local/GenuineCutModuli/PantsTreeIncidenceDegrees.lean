import Papers.WP.Proof.Local.GenuineCutModuli.PantsTreeIncidenceMoves

/-! At a trivalent opened pants vertex the cusp count and the graph degree
sum to three, because each literal incident half-side determines a neighbor. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 520000

open Function Set

namespace WP.V5.BoundaryRelabelProposal

open WP.RandomGeometry.PlanarCut

variable {n r k : ℕ}

local notation "G[" a "]" => graph (pantsCutOfIncidence a)
local notation "Cusp[" a "," v "]" => {i : Fin n // a (Sum.inl i) = v}
local notation "Side[" a "," v "]" => {s : HalfEdge r // a (Sum.inr s) = v}

private def otherSide (s : HalfEdge r) : HalfEdge r := (s.1,s.2.rev)

private theorem halfSide_pair (a : Incidence n r (Fin k)) (s : HalfEdge r) :
    edgePair (pantsCutOfIncidence a) s.1 = s(a (.inr s),a (.inr (otherSide s))) := by
  obtain ⟨j,i⟩ := s
  fin_cases i
  · rfl
  · exact Sym2.eq_swap

private theorem side_adj (a : Incidence n r (Fin k))
    (hNoLoops : ∀ j : Fin r, a (.inr (j,0)) ≠ a (.inr (j,1))) (s : HalfEdge r) :
    G[a].Adj (a (.inr s)) (a (.inr (otherSide s))) := by
  obtain ⟨j,i⟩ := s
  fin_cases i
  · exact ⟨hNoLoops j,j,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(hNoLoops j).symm,j,Or.inr ⟨rfl,rfl⟩⟩

private theorem side_same_edge (a : Incidence n r (Fin k))
    (hNoLoops : ∀ j : Fin r, a (.inr (j,0)) ≠ a (.inr (j,1)))
    (s t : HalfEdge r) (h₀ : s.1 = t.1) (h₁ : a (.inr s) = a (.inr t)) : s = t := by
  obtain ⟨j,i⟩ := s
  obtain ⟨j',i'⟩ := t
  change j = j' at h₀
  subst j'
  fin_cases i <;> fin_cases i'
  · rfl
  · exact (hNoLoops j h₁).elim
  · exact (hNoLoops j h₁.symm).elim
  · rfl

/-- The named incident half-sides index the neighboring pants vertices. -/
def pantsIncidenceHalfSidesEquivNeighbors (a : Incidence n r (Fin k))
    (hDistinct : Injective (edgePair (pantsCutOfIncidence a)))
    (hNoLoops : ∀ j : Fin r, a (.inr (j,0)) ≠ a (.inr (j,1)))
    (v : Fin k) : Side[a,v] ≃ G[a].neighborSet v := by
  let f (s : Side[a,v]) : G[a].neighborSet v :=
    ⟨a (.inr (otherSide s.val)),by
      obtain ⟨s,hs⟩ := s
      change G[a].Adj v (a (.inr (otherSide s)))
      rw [← hs]
      exact side_adj a hNoLoops s⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro s t h
    apply Subtype.ext
    have hOther : a (.inr (otherSide s.val)) = a (.inr (otherSide t.val)) :=
      congrArg Subtype.val h
    have hHere := s.property.trans t.property.symm
    have hPair : edgePair (pantsCutOfIncidence a) s.val.1 =
        edgePair (pantsCutOfIncidence a) t.val.1 := by
      rw [halfSide_pair a s.val,halfSide_pair a t.val,hHere,hOther]
    exact side_same_edge a hNoLoops s.val t.val (hDistinct hPair) hHere
  · rintro ⟨w,_,j,⟨h₀,h₁⟩ | ⟨h₀,h₁⟩⟩
    · exact ⟨⟨(j,0),h₀⟩,Subtype.ext h₁⟩
    · exact ⟨⟨(j,1),h₀⟩,Subtype.ext h₁⟩

private def pantsIncidenceSlotsEquiv (a : Incidence n r (Fin k)) (v : Fin k) :
    {s : Slot n r // a s = v} ≃ (Cusp[a,v] ⊕ Side[a,v]) where
  toFun
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr s,h⟩ => .inr ⟨s,h⟩
  invFun
    | .inl ⟨i,h⟩ => ⟨.inl i,h⟩
    | .inr ⟨s,h⟩ => ⟨.inr s,h⟩
  left_inv := by rintro ⟨i | s,h⟩ <;> rfl
  right_inv := by rintro (⟨i,h⟩ | ⟨s,h⟩) <;> rfl

/-- The cusp labels and graph adjacencies exhaust the three original slots. -/
theorem pantsIncidence_cusp_card_add_degree (a : Incidence n r (Fin k))
    (hTri : ∀ v : Fin k, Nat.card {s : Slot n r // a s = v} = 3)
    (hDistinct : Injective (edgePair (pantsCutOfIncidence a)))
    (hNoLoops : ∀ j : Fin r, a (.inr (j,0)) ≠ a (.inr (j,1)))
    (v : Fin k) :
    letI : Fintype (G[a].neighborSet v) := Fintype.ofFinite _
    Nat.card (Cusp[a,v]) + G[a].degree v = 3 := by
  classical
  dsimp only
  let _ : Fintype (G[a].neighborSet v) := Fintype.ofFinite _
  have hN : Nat.card (G[a].neighborSet v) = G[a].degree v :=
    Nat.card_eq_fintype_card.trans (SimpleGraph.card_neighborSet_eq_degree _ _)
  have hCards := Nat.card_congr (pantsIncidenceSlotsEquiv a v)
  rw [hTri v,Nat.card_sum,
    Nat.card_congr (pantsIncidenceHalfSidesEquivNeighbors a hDistinct hNoLoops v),hN] at hCards
  exact hCards.symm

end WP.V5.BoundaryRelabelProposal
