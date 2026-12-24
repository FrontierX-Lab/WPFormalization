import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! All six (2,2)-shuffles, with fixed representatives for the determinant orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Equiv

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Four

abbrev I := Fin 2 ⊕ Fin 2
abbrev Q := Perm.ModSumCongr (Fin 2) (Fin 2)
abbrev a : I := Sum.inl 0
abbrev b : I := Sum.inl 1
abbrev c : I := Sum.inr 0
abbrev d : I := Sum.inr 1

def rep : Fin 6 → Perm I :=
  ![1, swap b c, swap b d, swap a c, swap a d, swap a c * swap b d]

def index (i : Fin 6) : Q := Quotient.mk'' (rep i)

theorem card : Nat.card Q = 6 := by
  let g := Perm.sumCongrHom (Fin 2) (Fin 2)
  have h := g.range.card_eq_card_quotient_mul_card_subgroup
  have e := MonoidHom.ofInjective (show Function.Injective g from Perm.sumCongrHom_injective)
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card (α := Perm I),
    Nat.card_eq_fintype_card (α := Perm (Fin 2)), Fintype.card_perm, Fintype.card_perm,
    Fintype.card_sum, Fintype.card_fin] at h
  change 24 = Nat.card Q * 4 at h
  omega

private theorem distinct :
    ∀ i j : Fin 6, (∀ t : Fin 2, ((rep i)⁻¹ (rep j (Sum.inl t))).isLeft = true) → i = j := by
  decide

theorem injective : Function.Injective index := by
  intro i j h
  obtain ⟨⟨l, r⟩, he⟩ := QuotientGroup.eq.mp
    (show (rep i : Q) = (rep j : Q) from h)
  apply distinct
  intro t
  change (((rep i)⁻¹ * rep j) (Sum.inl t)).isLeft = true
  rw [← he]
  rfl

def enumerate : Fin 6 ≃ Q :=
  Equiv.ofBijective index (by
    classical
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact ⟨injective, card.symm⟩)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Four
