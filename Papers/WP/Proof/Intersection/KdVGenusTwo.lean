import Papers.WP.Proof.Intersection.KdVGenusTwoValues

/-! The whole genus-two KdV identity, including arbitrarily many marked
descendants, follows by string/dilaton from five exact rational core checks.
The checks use shared DVV/string/dilaton certificates and kernel-checked rational arithmetic, not native evaluation or an external oracle. -/

namespace WP

private theorem genus_two_core_shapes (L : List ℤ)
    (htwo : ∀ a ∈ L, 2 ≤ a) (hdim : L.sum = 4 + L.length) (hlen : L.length ≤ 4) :
    L = [5] ∨ L.Perm [2, 4] ∨ L = [3, 3] ∨ L.Perm [2, 2, 3] ∨ L = [2, 2, 2, 2] := by
  cases L with
  | nil => norm_num at hdim
  | cons a T =>
    have ha : 2 ≤ a := htwo a (by simp)
    cases T with
    | nil =>
      have he : a = 5 := by simpa using hdim
      simp [he]
    | cons b T =>
      have hb : 2 ≤ b := htwo b (by simp)
      cases T with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons,
          List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hdim
        have hc : (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 3) ∨ (a = 4 ∧ b = 2) := by omega
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | cons c T =>
        have hc : 2 ≤ c := htwo c (by simp)
        cases T with
        | nil =>
          simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons,
            List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hdim
          have he : (a = 2 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 3 ∧ c = 2) ∨
              (a = 3 ∧ b = 2 ∧ c = 2) := by omega
          rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
        | cons d T =>
          have hd : 2 ≤ d := htwo d (by simp)
          have ht : T = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
          subst T
          simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons,
            List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hdim
          have he : a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 := by omega
          rcases he with ⟨rfl, rfl, rfl, rfl⟩
          decide

noncomputable section

theorem firstKdVIdentity_genus_two (P : PsiTheory) (L : List ℤ) :
    FirstKdVIdentity P 2 L := by
  apply firstKdVIdentity_of_core P 2 (by omega) _ L
  intro K htwo hdim hlen
  have hc := genus_two_core_shapes K htwo (by simpa using hdim) (by omega)
  rcases hc with rfl | hp | rfl | hp | rfl
  · exact firstKdVIdentity_two_core_5 P
  · exact (firstKdVIdentity_perm P 2 hp).mpr (firstKdVIdentity_two_core_2_4 P)
  · exact firstKdVIdentity_two_core_3_3 P
  · exact (firstKdVIdentity_perm P 2 hp).mpr (firstKdVIdentity_two_core_2_2_3 P)
  · exact firstKdVIdentity_two_core_2_2_2_2 P

theorem integrated_first_kdv_genus_two (P : PsiTheory) (L : List ℤ) :
    (2 * (2 : ℝ) + (L.length : ℝ) - 1) * P.psi 2 (0 :: L) =
      P.psi 1 (List.replicate 4 0 ++ L) / 12 +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range 3,
        ∑ I ∈ (Finset.range L.length).powerset,
          P.psi j (List.replicate 2 0 ++ selected L I) *
            P.psi (2 - j) (List.replicate 2 0 ++ selected L ((Finset.range L.length) \ I)) := by
  simpa [FirstKdVIdentity, zeroDescendants, firstKdVSeparating, descendantConvolution,
    div_eq_mul_inv, mul_comm] using firstKdVIdentity_genus_two P L


end
end WP
