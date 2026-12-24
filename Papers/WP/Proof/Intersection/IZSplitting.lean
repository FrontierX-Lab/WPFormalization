import Papers.WP.Proof.Intersection.IZIntersectionCoefficients
import Papers.WP.Proof.Intersection.BackgroundSplitting

/-! Exact finite separating convolution for the two-zero, all-two intersection
coefficients. Dimension removes all terms except the matching positive genera. -/
noncomputable section
namespace WP
open scoped BigOperators

/-- The dimension equation for two zero insertions and `k` degree-two
insertions is exactly `k + 1 = 3*g`. -/
theorem psi_two_zeros_twos_vanish (P : PsiTheory) (g k : ℕ) (h : k + 1 ≠ 3 * g) :
    P.psi g (List.replicate 2 0 ++ List.replicate k 2) = 0 := by
  apply P.vanish g _ (Or.inr (Or.inr ?_))
  simp only [List.sum_append, List.sum_replicate, List.length_append, List.length_replicate,
    nsmul_eq_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_ofNat]
  omega

@[simp] theorem psi_genus_zero_two_zeros_twos (P : PsiTheory) (k : ℕ) :
    P.psi 0 (List.replicate 2 0 ++ List.replicate k 2) = 0 :=
  psi_two_zeros_twos_vanish P 0 k (by omega)

/-- At a fixed interior genus, exactly one subset cardinality survives. Its
binomial multiplicity cancels the two factorial normalizations. -/
theorem iz_splitting_fixed_genus (P : PsiTheory) (g n j : ℕ)
    (hn : n + 2 = 3 * g) (hj : j ∈ Finset.Icc 1 (g - 1)) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      (P.psi j (List.replicate 2 0 ++ List.replicate k 2) *
        P.psi (g - j) (List.replicate 2 0 ++ List.replicate (n - k) 2))) /
      (n.factorial : ℝ) =
      izIntersectionCoefficient P j * izIntersectionCoefficient P (g - j) := by
  have hj' := Finset.mem_Icc.mp hj
  have hk : 3 * j - 1 ≤ n := by omega
  have hcomp : n - (3 * j - 1) = 3 * (g - j) - 1 := by omega
  have hsingle : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
      (P.psi j (List.replicate 2 0 ++ List.replicate k 2) *
        P.psi (g - j) (List.replicate 2 0 ++ List.replicate (n - k) 2))) =
      (n.choose (3 * j - 1) : ℝ) *
      (P.psi j (List.replicate 2 0 ++ List.replicate (3 * j - 1) 2) *
        P.psi (g - j) (List.replicate 2 0 ++ List.replicate (n - (3 * j - 1)) 2)) := by
    apply Finset.sum_eq_single (3 * j - 1)
    · intro k hk' hne
      rw [psi_two_zeros_twos_vanish P j k (by omega)]
      ring
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rw [hsingle]
  have hfactor := exponential_weight_split (1 : ℝ) n (3 * j - 1) hk
  simp only [one_pow] at hfactor
  calc
    _ = ((n.choose (3 * j - 1) : ℝ) * (1 / (n.factorial : ℝ))) *
        (P.psi j (List.replicate 2 0 ++ List.replicate (3 * j - 1) 2) *
          P.psi (g - j) (List.replicate 2 0 ++ List.replicate (n - (3 * j - 1)) 2)) := by ring
    _ = (1 / ((3 * j - 1).factorial : ℝ) * (1 / ((n - (3 * j - 1)).factorial : ℝ))) *
        (P.psi j (List.replicate 2 0 ++ List.replicate (3 * j - 1) 2) *
          P.psi (g - j) (List.replicate 2 0 ++ List.replicate (n - (3 * j - 1)) 2)) := by
      rw [hfactor]
    _ = _ := by rw [hcomp]; unfold izIntersectionCoefficient; ring

/-- The full finite subset sum, including the unstable endpoint genera,
equals the convolution of the actual normalized positive-genus coefficients. -/
theorem iz_splitting_normalized_of_dimension (P : PsiTheory) (g n : ℕ)
    (hg : 2 ≤ g) (hn : n + 2 = 3 * g) :
    (∑ j ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range n).powerset,
      P.psi j (List.replicate 2 0 ++ selected (List.replicate n 2) I) *
        P.psi (g - j) (List.replicate 2 0 ++
          selected (List.replicate n 2) (Finset.range n \ I))) /
      (n.factorial : ℝ) =
      ∑ j ∈ Finset.Icc 1 (g - 1),
        izIntersectionCoefficient P j * izIntersectionCoefficient P (g - j) := by
  have hsum (j : ℕ) := sum_selected_replicate n (2 : ℤ)
    (fun d e => P.psi j (List.replicate 2 0 ++ d) *
      P.psi (g - j) (List.replicate 2 0 ++ e))
  simp_rw [hsum]
  rw [Finset.sum_div]
  have hsub : Finset.Icc 1 (g - 1) ⊆ Finset.range (g + 1) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ j ∈ Finset.Icc 1 (g - 1),
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (P.psi j (List.replicate 2 0 ++ List.replicate k 2) *
            P.psi (g - j) (List.replicate 2 0 ++ List.replicate (n - k) 2))) /
          (n.factorial : ℝ) := by
      symm
      apply Finset.sum_subset hsub
      intro j hj hnot
      have hjg : j ≤ g := by have := Finset.mem_range.mp hj; omega
      have he : j = 0 ∨ j = g := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      rcases he with rfl | rfl
      · simp only [psi_genus_zero_two_zeros_twos, zero_mul, mul_zero, Finset.sum_const_zero,
          zero_div]
      · simp only [Nat.sub_self, psi_genus_zero_two_zeros_twos, mul_zero,
          Finset.sum_const_zero, zero_div]
    _ = _ := Finset.sum_congr rfl (fun j hj => iz_splitting_fixed_genus P g n j hn hj)

/-- The separating convolution at the precise KdV dimension `n = 3*g - 2`. -/
theorem iz_splitting_normalized (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    (∑ j ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range (3 * g - 2)).powerset,
      P.psi j (List.replicate 2 0 ++ selected (List.replicate (3 * g - 2) 2) I) *
        P.psi (g - j) (List.replicate 2 0 ++
          selected (List.replicate (3 * g - 2) 2) (Finset.range (3 * g - 2) \ I))) /
      ((3 * g - 2).factorial : ℝ) =
      ∑ j ∈ Finset.Icc 1 (g - 1),
        izIntersectionCoefficient P j * izIntersectionCoefficient P (g - j) :=
  iz_splitting_normalized_of_dimension P g (3 * g - 2) hg (by omega)

end WP
