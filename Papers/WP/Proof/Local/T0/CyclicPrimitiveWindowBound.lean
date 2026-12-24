import Papers.WP.Proof.Local.T0.RootedHolonomyWindows
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Set.Card

/-! The algebraic cyclic branch in v5 App. T. A primitive element of the
AMBIENT subgroup which belongs to an actual cyclic subgroup has only the two
generator orientations. Establishing cyclic support for a thin root remains a
separate geometric obligation, not an assumed local-limit theorem. -/
noncomputable section
open Set
open scoped UpperHalfPlane

namespace WP.V5.RootedHolonomy

/-- Ambient primitivity excludes all positive and negative powers of absolute value ≥2. -/
theorem primitive_eq_generator_or_inverse (Γ : Subgroup G) {c a : G}
    (hc : c ∈ Γ) (ha : PrimitiveIn Γ a) (hcyclic : a ∈ Subgroup.zpowers c) :
    a = c ∨ a = c⁻¹ := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hcyclic
  rcases n with n | n
  · cases n with
    | zero => exact False.elim (ha.2.1 (by simp))
    | succ n =>
      cases n with
      | zero => exact Or.inl (by simp)
      | succ n =>
        exact False.elim (ha.2.2 c hc (n + 2) (by omega) (by
          rw [Int.ofNat_eq_natCast, zpow_natCast]))
  · cases n with
    | zero => exact Or.inr (by simp)
    | succ n =>
      exact False.elim (ha.2.2 c⁻¹ (Γ.inv_mem hc) (n + 2) (by omega)
        (by simp [zpow_negSucc, inv_pow]))

/-- The original primitive window has at most two atoms if its ACTUAL elements
are carried by a cyclic subgroup with generator in Γ. No orientation is discarded. -/
theorem primitiveWindow_card_le_two_of_cyclic (Γ : Subgroup G) (R : ℝ)
    (c : G) (hc : c ∈ Γ)
    (hcyclic : ∀ a ∈ primitiveWindow Γ R, a ∈ Subgroup.zpowers c) :
    (primitiveWindow Γ R).Finite ∧ (primitiveWindow Γ R).ncard ≤ 2 := by
  have hsub : primitiveWindow Γ R ⊆ {c, c⁻¹} := by
    intro a ha
    exact (mem_insert_iff.mpr <| (primitive_eq_generator_or_inverse Γ hc ha.1
      (hcyclic a ha)).imp_right (fun h => mem_singleton_iff.mpr h))
  have hpair : ({c, c⁻¹} : Set G).Finite := (finite_singleton _).insert _
  refine ⟨hpair.subset hsub, (ncard_le_ncard hsub hpair).trans ?_⟩
  calc
    ({c, c⁻¹} : Set G).ncard ≤ ({c⁻¹} : Set G).ncard + 1 := ncard_insert_le _ _
    _ = 2 := by simp

end WP.V5.RootedHolonomy
