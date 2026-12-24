import Papers.WP.Proof.External.KdV

/-!
# One-point intersection numbers from the first KdV equation

The existing classical first integrated KdV input specializes to a scalar
genus recurrence. The separating term vanishes because a factor has two zero
insertions. Four applications of string lower the remaining descendant.

This module proves the complete reduction of the one-point formula to the
independently registered `INT-KDV` input. It does not remove that input's
deferred proof or construct the geometric ψ-theory.
-/

noncomputable section
namespace WP

/-- Two zero descendants vanish in every genus by the dimension convention. -/
theorem psi_two_zeros (P : PsiTheory) (g : ℕ) : P.psi g [0, 0] = 0 := by
  apply P.vanish
  right
  right
  simp only [List.sum_cons, List.sum_nil, zero_add, List.length_cons, List.length_nil]
  omega

/-- String removes one zero insertion next to a single arbitrary signed degree. -/
theorem psi_zeros_single_step (P : PsiTheory) (g k : ℕ) (hg : 1 ≤ g) (d : ℤ) :
    P.psi g (List.replicate (k + 1) 0 ++ [d]) =
      P.psi g (List.replicate k 0 ++ [d - 1]) := by
  let L : List ℤ := List.replicate k 0 ++ [d]
  have hlen : L.length = k + 1 := by simp [L]
  have hs : Stable g L.length := by unfold Stable; omega
  have h := P.string g L hs
  have hleft : 0 :: L = List.replicate (k + 1) 0 ++ [d] := by
    simp [L, List.replicate_succ]
  rw [hleft, hlen, Finset.sum_range_succ] at h
  have hz : (∑ j ∈ Finset.range k, P.psi g (L.set j (L[j]! - 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hget : L[j]! = 0 := by
      apply List.getElem!_of_getElem?
      change (List.replicate k (0 : ℤ) ++ [d])[j]? = some 0
      rw [List.getElem?_append_left (by simpa using hj')]
      simp [hj']
    rw [hget]
    apply P.vanish
    right
    left
    exact ⟨-1, by simpa using List.mem_set (show j < L.length by omega) (-1 : ℤ),
      by norm_num⟩
  rw [hz, zero_add] at h
  have hget : L[k]! = d := by
    apply List.getElem!_of_getElem?
    simp [L]
  have hset : L.set k (d - 1) = List.replicate k 0 ++ [d - 1] := by
    simp [L, List.set_append_right]
  simpa only [hget, hset] using h

/-- Repeated string lowers a single descendant by the number of zero insertions. -/
theorem psi_zeros_single (P : PsiTheory) (g k : ℕ) (hg : 1 ≤ g) (d : ℤ) :
    P.psi g (List.replicate k 0 ++ [d]) = P.psi g [d - k] := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [psi_zeros_single_step P g k hg, ih]
    congr 2
    push_cast
    ring

/-- The singleton-tail first KdV equation has no separating contribution. -/
theorem one_point_kdv_recurrence (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    (24 * (g : ℝ)) * pure P g [3 * g - 2] = pure P (g - 1) [3 * (g - 1) - 2] := by
  have h := External.integrated_first_kdv P g (by omega)
    [((3 * g - 1 : ℕ) : ℤ)] (by simp)
  have hz : (∑ j ∈ Finset.range (g + 1),
      ∑ I ∈ (Finset.range [((3 * g - 1 : ℕ) : ℤ)].length).powerset,
        P.psi j (List.replicate 2 0 ++ selected [((3 * g - 1 : ℕ) : ℤ)] I) *
          P.psi (g - j) (List.replicate 2 0 ++ selected [((3 * g - 1 : ℕ) : ℤ)]
            ((Finset.range [((3 * g - 1 : ℕ) : ℤ)].length) \ I))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    norm_num [selected, show ({0} : Finset ℕ).powerset = {∅, {0}} by decide,
      Finset.sum_insert, psi_two_zeros]
  rw [hz, mul_zero, add_zero] at h
  have hleft : P.psi g [0, ((3 * g - 1 : ℕ) : ℤ)] = pure P g [3 * g - 2] := by
    have hs := psi_zeros_single P g 1 (by omega) ((3 * g - 1 : ℕ) : ℤ)
    simpa [pure, show ((3 * g - 1 : ℕ) : ℤ) - 1 = ((3 * g - 2 : ℕ) : ℤ) by omega]
      using hs
  have hright : P.psi (g - 1) (List.replicate 4 0 ++ [((3 * g - 1 : ℕ) : ℤ)]) =
      pure P (g - 1) [3 * (g - 1) - 2] := by
    rw [psi_zeros_single P (g - 1) 4 (by omega)]
    simp only [pure, List.map_cons, List.map_nil, Int.ofNat_eq_natCast]
    congr 2
    omega
  rw [hleft, hright] at h
  norm_num only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, add_zero, add_sub_cancel_right] at h
  linarith

/-- The exact one-point formula, conditional only on the existing classical KdV input. -/
theorem one_point_from_kdv (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    pure P g [3 * g - 2] = 1 / ((24 : ℝ) ^ g * g.factorial) := by
  induction g with
  | zero => omega
  | succ g ih =>
    by_cases hz : g = 0
    · subst g
      norm_num [pure, P.base₁]
    · have hgpos : 1 ≤ g := by omega
      have h := one_point_kdv_recurrence P (g + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      rw [ih hgpos] at h
      have hgne : (g : ℝ) + 1 ≠ 0 := by positivity
      have hf : (g.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero g
      rw [pow_succ, Nat.factorial_succ]
      push_cast at h ⊢
      field_simp at h ⊢
      nlinarith

end WP
