import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStar

/-! Identification of the vertices from the partition of the outer half-edges. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

namespace Star

variable (P : Star g i D) (Q : Star g i E)

def Same : Prop := ∀ e f, P.far e = P.far f ↔ Q.far e = Q.far f

theorem same_nodes (h : P.Same Q) (u v : Option (Fin r)) :
    P.atNode u = P.atNode v ↔ Q.atNode u = Q.atNode v := by
  cases u <;> cases v
  · exact iff_of_true rfl rfl
  · exact iff_of_false (P.outer _).symm (Q.outer _).symm
  · exact iff_of_false (P.outer _) (Q.outer _)
  exact h _ _

theorem transport (h : P.Same Q) :
    ∃ φ : Fin D.components ≃ Fin E.components,
      φ (D.cuspVertex i) = E.cuspVertex i ∧ ∀ e, φ (P.far e) = Q.far e := by
  let f := Q.atNode ∘ surjInv P.covers
  have hf (u) : f (P.atNode u) = Q.atNode u :=
    (P.same_nodes Q h _ _).mp (surjInv_eq P.covers _)
  have hb : Bijective f := by
    constructor
    · intro a b
      obtain ⟨u,rfl⟩ := P.covers a
      obtain ⟨v,rfl⟩ := P.covers b
      rw [hf,hf]
      exact (P.same_nodes Q h _ _).mpr
    intro b
    obtain ⟨v,rfl⟩ := Q.covers b
    exact ⟨_,hf v⟩
  exact ⟨Equiv.ofBijective f hb,hf none,fun e => hf (some e)⟩

theorem align (a b : Fin 2) : (if decide (a ≠ b) then a.rev else a) = b ∧
    (if decide (a ≠ b) then a.rev.rev else a.rev) = b.rev := by
  fin_cases a <;> fin_cases b <;> decide

theorem iso (h : P.Same Q)
    (hg : ∀ e, E.genus (Q.far e) = D.genus (P.far e))
    (hc : ∀ t e, D.cuspVertex t = P.far e ↔ E.cuspVertex t = Q.far e) :
    Nonempty (D.Isomorphism E) := by
  obtain ⟨φ,hr,hf⟩ := P.transport Q h
  refine ⟨⟨φ,fun e => decide (P.side e ≠ Q.side e),?_,?_,?_⟩⟩
  · intro c
    obtain ⟨_|e,rfl⟩ := P.covers c
    · rw [atNode,hr,Q.zero,P.zero]
    rw [atNode,hf,hg]
  · intro j
    by_cases hp : D.cuspVertex j = D.cuspVertex i
    · rw [hp,hr]
      by_contra! h'
      obtain ⟨e,he⟩ := Q.outer_cases h'.symm
      exact P.outer e (((hc j e).mpr he.symm).symm.trans hp)
    obtain ⟨e,he⟩ := P.outer_cases hp
    rw [← he,hf]
    exact ((hc _ _).mp he.symm).symm
  intro e j
  rcases side_cases j (P.side e) with rfl|rfl
  · rw [(align _ _).1,P.near,hr,Q.near]
  rw [(align _ _).2]
  exact hf e

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
