import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCommonVertex

/-! Forgetting auxiliary pants cuffs retains all three ends of a fully incident trinion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

namespace Star

variable {q b : ℕ} {ι : Fin q ↪ Fin r} {old : Fin b → Fin n}

structure Fine (D : MulticurveCutData n r) (i : Fin n) (ι : Fin q ↪ Fin r)
    (old : Fin b → Fin n) where
  distinct : Injective old
  cusp : ∀ a, D.cuspVertex (old a) = D.cuspVertex i
  incident : ∀ e, ∃ s, D.edgeVertex (ι e,s) = D.cuspVertex i
  total : b + q = 3
  planar : D.genus (D.cuspVertex i) = 0
  count : D.boundaryCount (D.cuspVertex i) = 3

namespace Fine

variable (P : Fine D i ι old)

def slots : Fin b ⊕ Fin q → D.Boundary (D.cuspVertex i)
  | .inl a => .inl ⟨old a,P.cusp a⟩
  | .inr e => .inr ⟨(ι e,(P.incident e).choose),(P.incident e).choose_spec⟩

theorem inject : Injective P.slots := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (P.distinct (congrArg Subtype.val (Sum.inl.inj h)))
  · cases h
  · cases h
  exact congrArg Sum.inr (ι.injective (congrArg Prod.fst (congrArg Subtype.val (Sum.inr.inj h))))

theorem onto : Surjective P.slots := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨P.inject,?_⟩).2
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,P.total]
  exact P.count.symm

include P in
theorem retained {e : Fin r} {s : Fin 2} (h : D.edgeVertex (e, s) = D.cuspVertex i) :
    e ∈ range ι := by
  obtain ⟨a|d,hd⟩ := P.onto (.inr ⟨_,h⟩)
  · cases hd
  exact ⟨d,congrArg Prod.fst (congrArg Subtype.val (Sum.inr.inj hd))⟩

include P in
theorem isolated (v : Fin D.components) :
    ¬ D.DeletedAdjacent ι (D.cuspVertex i) v := by
  rintro ⟨_,h,h₁|h₁⟩
  · exact h (P.retained h₁.1)
  exact h (P.retained h₁.1)

end Fine
end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
