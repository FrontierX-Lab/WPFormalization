import Papers.WP.Proof.Intersection.KdVCombinatorics
import Papers.WP.Proof.Intersection.BackgroundMerging

/-! The exact unweighted pivot-two Virasoro equation, for every genus and
arbitrary labelled descendant tail. It supplies coefficients needed for a
formal differential-operator approach to KdV; it is not itself the KdV equation. -/

noncomputable section
namespace WP

lemma doubleWeight_label_erase (L : List ℤ) (j : ℕ) (hj : j < L.length) :
    doubleWeight L = (oddFactorial L[j]!.toNat : ℝ) * doubleWeight (L.eraseIdx j) := by
  have hp := List.getElem_cons_eraseIdx_perm hj
  simpa [doubleWeight_cons, hj] using (doubleWeight_perm hp).symm

lemma doubleWeight_selected_mul (L : List ℤ) (I : Finset ℕ) :
    doubleWeight (selected L I) * doubleWeight (selected L ((Finset.range L.length) \ I)) =
      doubleWeight L := by
  rw [← doubleWeight_append]
  exact doubleWeight_perm (selected_partition_perm L I)

lemma doubleWeight_raise_label (L : List ℤ) (j : ℕ) (hj : j < L.length)
    (hpos : 0 ≤ L[j]!) :
    doubleWeight ((L[j]! + 1) :: L.eraseIdx j) =
      (2 * (L[j]! : ℝ) + 3) * doubleWeight L := by
  rw [doubleWeight_cons, doubleWeight_label_erase L j hj]
  have hi : (L[j]! + 1).toNat = L[j]!.toNat + 1 := by omega
  rw [hi, oddFactorial_succ]
  have hc : ((L[j]!.toNat : ℕ) : ℝ) = (L[j]! : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos
  push_cast
  rw [hc]
  ring

/-- The genus-positive pivot-two Virasoro equation in the original unweighted
normalization, including every ordered labelled separating contribution. -/
theorem psi_dvv_pivot_two (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) (L : List ℤ)
    (hL : ∀ a ∈ L, 0 ≤ a) :
    15 * P.psi g (2 :: L) =
      (∑ j ∈ Finset.range L.length,
        (2 * (L[j]! : ℝ) + 1) * (2 * (L[j]! : ℝ) + 3) *
          P.psi g ((L[j]! + 1) :: L.eraseIdx j)) +
      (1 / 2 : ℝ) * P.psi (g - 1) (0 :: 0 :: L) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (g + 1),
        descendantConvolution (fun K => P.psi j (0 :: K))
          (fun K => P.psi (g - j) (0 :: K)) L := by
  by_cases hs : 2 ≤ complexity g (L.length + 1)
  · have h := P.dvv g 2 L hL hs
    have hg0 : g ≠ 0 := by omega
    simp only [dvvRHS, hg0, ite_false, Nat.reduceSub, Finset.sum_range_one,
      Nat.cast_zero, Nat.cast_ofNat, sub_zero] at h
    have hw0 (g : ℕ) (K : List ℤ) : weighted P.psi g (0 :: K) =
        doubleWeight K * P.psi g (0 :: K) := by
      simp [weighted, doubleWeight_cons, oddFactorial]
    have hw00 : weighted P.psi (g - 1) ((0 : ℤ) :: ((2 : ℤ) - 2) :: L) =
        doubleWeight L * P.psi (g - 1) (0 :: 0 :: L) := by
      norm_num [weighted, doubleWeight_cons, oddFactorial]
    have hw2 : weighted P.psi g ((2 : ℤ) :: L) =
        doubleWeight L * (15 * P.psi g (2 :: L)) := by
      norm_num [weighted, doubleWeight_cons, oddFactorial, Finset.prod_range_succ]
      ring
    have hmerge : (∑ j ∈ Finset.range L.length,
        (2 * (L[j]! : ℝ) + 1) * weighted P.psi g (((2 : ℤ) + L[j]! - 1) :: L.eraseIdx j)) =
        doubleWeight L * (∑ j ∈ Finset.range L.length,
          (2 * (L[j]! : ℝ) + 1) * (2 * (L[j]! : ℝ) + 3) *
            P.psi g ((L[j]! + 1) :: L.eraseIdx j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hpos := hL L[j]! (by simp [hj'])
      rw [show (2 : ℤ) + L[j]! - 1 = L[j]! + 1 by ring]
      unfold weighted
      rw [doubleWeight_raise_label L j hj' hpos]
      ring
    have hsplit : (∑ j ∈ Finset.range (g + 1),
        ∑ I ∈ (Finset.range L.length).powerset,
          weighted P.psi j ((0 : ℤ) :: selected L I) *
            weighted P.psi (g - j) (((2 : ℤ) - 2) :: selected L ((Finset.range L.length) \ I))) =
        doubleWeight L * ∑ j ∈ Finset.range (g + 1),
          descendantConvolution (fun K => P.psi j (0 :: K))
            (fun K => P.psi (g - j) (0 :: K)) L := by
      simp only [sub_self, hw0, descendantConvolution, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro I hI
      rw [show doubleWeight (selected L I) * P.psi j (0 :: selected L I) *
          (doubleWeight (selected L ((Finset.range L.length) \ I)) *
            P.psi (g - j) (0 :: selected L ((Finset.range L.length) \ I))) =
          (doubleWeight (selected L I) * doubleWeight (selected L ((Finset.range L.length) \ I))) *
            (P.psi j (0 :: selected L I) * P.psi (g - j) (0 :: selected L ((Finset.range L.length) \ I))) by ring,
        doubleWeight_selected_mul]
    rw [hw2, hmerge, hw00, hsplit] at h
    apply mul_left_cancel₀ (ne_of_gt (doubleWeight_pos L))
    nlinarith [h]
  · have hg1 : g = 1 := by unfold complexity at hs; omega
    have hnil : L = [] := List.length_eq_zero_iff.mp (by unfold complexity at hs; omega)
    subst g
    subst L
    have hz (g : ℕ) : P.psi g [0] = 0 := by
      apply P.vanish
      right
      right
      norm_num
      omega
    have h2 : P.psi 1 [2] = 0 := P.vanish 1 [2] (Or.inr (Or.inr (by norm_num)))
    have h00 : P.psi 0 [0, 0] = 0 := P.vanish 0 [0, 0] (Or.inl (by norm_num [Stable]))
    norm_num [h2, h00, descendantConvolution_nil, hz, Finset.sum_range_succ]


end WP
