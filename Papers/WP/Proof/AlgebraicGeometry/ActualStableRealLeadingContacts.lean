import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStarClasses

/-! At most three incident ends force the three known ends to exhaust the chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

namespace Star

variable {b : ℕ}

structure Contacts (D : MulticurveCutData n r) (i : Fin n) (old : Fin b → Fin n) where
  distinct : Injective old
  cusp : ∀ a, D.cuspVertex (old a) = D.cuspVertex i
  incident : ∀ e, ∃ s, D.edgeVertex (e,s) = D.cuspVertex i
  total : b + r = 3
  bound : 2 * D.genus (D.cuspVertex i) + D.boundaryCount (D.cuspVertex i) ≤ 3

namespace Contacts

variable {old : Fin b → Fin n} (P : Contacts D i old)

def s (e : Fin r) : Fin 2 := (P.incident e).choose

def slots : Fin b ⊕ Fin r → D.Boundary (D.cuspVertex i)
  | .inl a => .inl ⟨old a,P.cusp a⟩
  | .inr e => .inr ⟨(e,P.s e),(P.incident e).choose_spec⟩

theorem inject : Injective P.slots := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (P.distinct (congrArg Subtype.val (Sum.inl.inj h)))
  · cases h
  · cases h
  exact congrArg Sum.inr (congrArg Prod.fst (congrArg Subtype.val (Sum.inr.inj h)))

include P in
theorem count : D.boundaryCount (D.cuspVertex i) = 3 ∧ D.genus (D.cuspVertex i) = 0 := by
  have h := Fintype.card_le_of_injective _ P.inject
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,P.total] at h
  change 3 ≤ D.boundaryCount _ at h
  have := P.bound
  omega

theorem onto : Surjective P.slots := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨P.inject,?_⟩).2
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,P.total]
  exact P.count.1.symm

include P in
theorem old_iff (t : Fin n) : D.cuspVertex t = D.cuspVertex i ↔ ∃ a, old a = t := by
  constructor
  · intro h
    obtain ⟨a|e,he⟩ := P.onto (.inl ⟨t,h⟩)
    · exact ⟨a,congrArg Subtype.val (Sum.inl.inj he)⟩
    cases he
  rintro ⟨a,rfl⟩
  exact P.cusp a

theorem no_outer (e : Fin r) : D.edgeVertex (e,(P.s e).rev) ≠ D.cuspVertex i := by
  intro h
  obtain ⟨a|d,hd⟩ := P.onto (.inr ⟨_,h⟩)
  · cases hd
  have he : (d,P.s d) = (e,(P.s e).rev) := congrArg Subtype.val (Sum.inr.inj hd)
  obtain ⟨rfl,hs⟩ := Prod.mk.inj he
  have ne (t : Fin 2) : t ≠ t.rev := by fin_cases t <;> decide
  exact ne _ hs

end Contacts
end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
