import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingGraphRecursion

/-! A trinion cut is a star with one or two outer vertices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

structure Star (g : ℕ) (i : Fin n) (D : MulticurveCutData n r) where
  side : Fin r → Fin 2
  near : ∀ e, D.edgeVertex (e,side e) = D.cuspVertex i
  outer : ∀ e, D.edgeVertex (e,(side e).rev) ≠ D.cuspVertex i
  zero : D.genus (D.cuspVertex i) = 0
  connected : D.ConnectedWithin Finset.univ
  euler : (∑ c, D.genus c) + r + 1 = g + D.components

namespace Star

variable (P : Star g i D)

def far (e : Fin r) := D.edgeVertex (e,(P.side e).rev)

theorem side_cases (a b : Fin 2) : a = b ∨ a = b.rev := by
  fin_cases a <;> fin_cases b <;> decide

theorem end_cases (e : Fin r) (j : Fin 2) :
    D.edgeVertex (e,j) = D.cuspVertex i ∨ D.edgeVertex (e,j) = P.far e := by
  rcases side_cases j (P.side e) with rfl|rfl
  · exact .inl (P.near e)
  exact .inr rfl

def atNode : Option (Fin r) → Fin D.components
  | none => D.cuspVertex i
  | some e => P.far e

theorem covers : Surjective P.atNode := by
  intro b
  have hb := P.connected.2 (D.cuspVertex i) (Finset.mem_univ _) b (Finset.mem_univ _)
  cases hb with
  | refl => exact ⟨none,rfl⟩
  | tail _ h =>
    obtain ⟨_,_,e,he⟩ := h
    obtain ⟨t,ht⟩ : ∃ t, D.edgeVertex (e,t) = b := by
      rcases he with h|h
      · exact ⟨1,h.2⟩
      exact ⟨0,h.2⟩
    rw [← ht]
    rcases P.end_cases e t with h|h
    · exact ⟨none,h.symm⟩
    exact ⟨some e,h.symm⟩

theorem outer_cases {b : Fin D.components} (hb : b ≠ D.cuspVertex i) :
    ∃ e, P.far e = b := by
  obtain ⟨_|e,he⟩ := P.covers b
  · exact (hb he.symm).elim
  exact ⟨e,he⟩

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
