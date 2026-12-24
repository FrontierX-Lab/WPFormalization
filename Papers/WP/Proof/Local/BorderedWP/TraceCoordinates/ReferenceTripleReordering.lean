import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false

namespace WP.V5.Local.BorderedWP.TraceCoordinates

universe u
variable {G : Type u} [Group G]

/-- Reorder the true peripheral product in physical label order, reversing orientations if needed. -/
theorem reorder_peripheral_triple (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : G) (h : a * b * c = 1) :
    ∃ x : Fin 3 → G, x 0 * x 1 * x 2 = 1 ∧
      (x i = a ∨ x i = a⁻¹) ∧ (x j = b ∨ x j = b⁻¹) ∧ (x k = c ∨ x k = c⁻¹) := by
  have hc : c = (a * b)⁻¹ := by
    rw [← mul_left_cancel_iff (a := a * b), h, mul_inv_cancel]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  · exact ⟨![a,b,c], h, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  · refine ⟨![a⁻¹,c⁻¹,b⁻¹], ?_, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
    change a⁻¹ * c⁻¹ * b⁻¹ = 1
    rw [hc]
    group
  · refine ⟨![b⁻¹,a⁻¹,c⁻¹], ?_, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
    change b⁻¹ * a⁻¹ * c⁻¹ = 1
    rw [hc]
    group
  · refine ⟨![c,a,b], ?_, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    change c * a * b = 1
    rw [hc]
    group
  · refine ⟨![b,c,a], ?_, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    change b * c * a = 1
    rw [hc]
    group
  · refine ⟨![c⁻¹,b⁻¹,a⁻¹], ?_, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
    change c⁻¹ * b⁻¹ * a⁻¹ = 1
    rw [hc]
    group

/-- Any reordered relation with the two original generating classes still generates the full deck. -/
theorem generated_pair_of_reordered_triple {a b : G} (hGen : Subgroup.closure {a,b} = ⊤)
    (x : Fin 3 → G) (hp : x 0 * x 1 * x 2 = 1)
    {i j : Fin 3} (ha : x i = a ∨ x i = a⁻¹) (hb : x j = b ∨ x j = b⁻¹) :
    Subgroup.closure {x 0,x 1} = ⊤ := by
  let S := Subgroup.closure {x 0,x 1}
  have h0 : x 0 ∈ S := Subgroup.subset_closure (Or.inl rfl)
  have h1 : x 1 ∈ S := Subgroup.subset_closure (Or.inr rfl)
  have he : x 2 = (x 0 * x 1)⁻¹ := by
    rw [← mul_left_cancel_iff (a := x 0 * x 1), hp, mul_inv_cancel]
  have h2 : x 2 ∈ S := he ▸ S.inv_mem (S.mul_mem h0 h1)
  have hall (t : Fin 3) : x t ∈ S := by fin_cases t <;> assumption
  have ha' : a ∈ S := by
    rcases ha with e | e
    · exact e ▸ hall i
    · simpa only [e, inv_inv] using S.inv_mem (hall i)
  have hb' : b ∈ S := by
    rcases hb with e | e
    · exact e ▸ hall j
    · simpa only [e, inv_inv] using S.inv_mem (hall j)
  apply top_unique
  rw [← hGen]
  exact (Subgroup.closure_le S).mpr (by
    rintro t (rfl | rfl)
    · exact ha'
    · exact hb')

/-- A generating pair cannot commute if an actual original pair fails to commute. -/
theorem generated_pair_noncommute_of_noncommuting {a b x y : G} (hG : Subgroup.closure {x,y} = ⊤)
    (hN : ¬Commute a b) : ¬Commute x y := by
  intro h
  have hC : IsMulCommutative (Subgroup.closure {x,y}) :=
    Subgroup.isMulCommutative_closure (by
      rintro u (rfl | rfl) v (rfl | rfl) _
      · exact Commute.refl _
      · exact h
      · exact h.symm
      · exact Commute.refl _)
  let : IsMulCommutative (⊤ : Subgroup G) := hG ▸ hC
  apply hN
  have h' := mul_comm' (⟨a,Subgroup.mem_top _⟩ : (⊤ : Subgroup G))
    (⟨b,Subgroup.mem_top _⟩ : (⊤ : Subgroup G))
  change a * b = b * a
  exact congrArg Subtype.val h'

end WP.V5.Local.BorderedWP.TraceCoordinates

#print axioms WP.V5.Local.BorderedWP.TraceCoordinates.reorder_peripheral_triple
#print axioms WP.V5.Local.BorderedWP.TraceCoordinates.generated_pair_of_reordered_triple
#print axioms WP.V5.Local.BorderedWP.TraceCoordinates.generated_pair_noncommute_of_noncommuting
