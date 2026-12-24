import Papers.WP.Proof.Intersection.KdVReduction
import Papers.WP.Proof.Intersection.OnePoint

/-! Exact two-point consequences of the independently registered first KdV
identity. These preserve arbitrary genus and signed degree zero conventions. -/
noncomputable section
namespace WP

lemma zeroDescendants_pair_step (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g)
    (k : ℕ) (a b : ℤ) :
    zeroDescendants P g (k + 1) [a, b] =
      zeroDescendants P g k [a - 1, b] + zeroDescendants P g k [a, b - 1] := by
  have h := zeroDescendants_string P g k [a, b] (by
    simp only [Stable, List.length_cons, List.length_nil]
    omega)
  simpa only [zeroDescendants, List.replicate_succ', List.append_assoc,
    List.singleton_append, descendantLowering_cons, descendantLowering_nil, add_zero] using h

lemma zeroDescendants_pair_four (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) (a b : ℤ) :
    zeroDescendants P g 4 [a, b] =
      P.psi g [a - 4, b] + 4 * P.psi g [a - 3, b - 1] +
      6 * P.psi g [a - 2, b - 2] + 4 * P.psi g [a - 1, b - 3] +
      P.psi g [a, b - 4] := by
  rw [zeroDescendants_pair_step P g hg 3]
  simp only [zeroDescendants_pair_step P g hg 2, zeroDescendants_pair_step P g hg 1,
    zeroDescendants_pair_step P g hg 0]
  norm_num only [zeroDescendants, List.replicate_zero, List.nil_append]
  ring_nf

lemma firstKdVSeparating_pair (P : PsiTheory) (g : ℕ) (a b : ℤ) :
    firstKdVSeparating P g [a, b] =
      ∑ j ∈ Finset.range (g + 1),
        (P.psi j [0, 0, a] * P.psi (g - j) [0, 0, b] +
         P.psi j [0, 0, b] * P.psi (g - j) [0, 0, a]) := by
  unfold firstKdVSeparating
  apply Finset.sum_congr rfl
  intro j hj
  simp only [descendantConvolution_cons, descendantConvolution_nil, zeroDescendants,
    List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
    psi_two_zeros, zero_mul, mul_zero, add_zero, zero_add]

/-- A full-genus adjacent two-point recurrence. The genus-lowering term is
the exact fourth binomial lowering; the separating term retains the two
labelled singleton splits, with no moment or numerical bound hypothesis. -/
theorem psi_twoPoint_kdv_recurrence (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 * (g : ℝ) + 1) * (P.psi g [a - 1, b] + P.psi g [a, b - 1]) =
      (P.psi (g - 1) [a - 4, b] + 4 * P.psi (g - 1) [a - 3, b - 1] +
       6 * P.psi (g - 1) [a - 2, b - 2] + 4 * P.psi (g - 1) [a - 1, b - 3] +
       P.psi (g - 1) [a, b - 4]) / 12 +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (g + 1),
        (P.psi j [0, 0, a] * P.psi (g - j) [0, 0, b] +
         P.psi j [0, 0, b] * P.psi (g - j) [0, 0, a]) := by
  have h := External.integrated_first_kdv P g (by omega) [a, b] (by simpa using And.intro ha hb)
  change (2 * (g : ℝ) + ([a, b] : List ℤ).length - 1) *
      zeroDescendants P g 1 [a, b] =
    zeroDescendants P (g - 1) 4 [a, b] / 12 + (1 / 2 : ℝ) * firstKdVSeparating P g [a, b] at h
  rw [zeroDescendants_pair_step P g (by omega) 0,
    zeroDescendants_pair_four P (g - 1) (by omega), firstKdVSeparating_pair] at h
  norm_num only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat,
    zeroDescendants, List.replicate_zero, List.nil_append] at h
  convert h using 1
  ring

/-- The two-zero single-tail correlator is a sparse one-point series, with
its genus-zero term supplied by the actual three-point base. -/
theorem psi_twoZeros_single_exact (P : PsiTheory) (g : ℕ) (a : ℤ) :
    P.psi g [0, 0, a] =
      if a = 3 * (g : ℤ) then 1 / ((24 : ℝ) ^ g * g.factorial) else 0 := by
  by_cases ha : a = 3 * (g : ℤ)
  · rw [ite_eq_left ha, ha]
    by_cases hg : g = 0
    · subst g
      norm_num [P.base₀]
    · have hgpos : 1 ≤ g := by omega
      have hs := psi_zeros_single P g 2 hgpos (3 * (g : ℤ))
      have hcast : 3 * (g : ℤ) - 2 = ((3 * g - 2 : ℕ) : ℤ) := by omega
      norm_num only [List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, Nat.cast_ofNat] at hs
      rw [hs, hcast]
      exact one_point_from_kdv P g hgpos
  · rw [ite_eq_right ha]
    apply P.vanish
    right
    right
    simp only [List.sum_cons, List.sum_nil, add_zero, zero_add,
      List.length_cons, List.length_nil]
    omega

lemma zeroDescendants_pair_step_stable (P : PsiTheory) (g k : ℕ)
    (hs : Stable g (k + 2)) (a b : ℤ) :
    zeroDescendants P g (k + 1) [a, b] =
      zeroDescendants P g k [a - 1, b] + zeroDescendants P g k [a, b - 1] := by
  have h := zeroDescendants_string P g k [a, b] (by simpa using hs)
  simpa only [zeroDescendants, List.replicate_succ', List.append_assoc,
    List.singleton_append, descendantLowering_cons, descendantLowering_nil, add_zero] using h

/-- Three string steps stop at a stable three-point object even in genus zero. -/
lemma psi_fourZeros_pair_to_one (P : PsiTheory) (g : ℕ) (a b : ℤ) :
    P.psi g [0, 0, 0, 0, a, b] =
      P.psi g [0, a - 3, b] + 3 * P.psi g [0, a - 2, b - 1] +
      3 * P.psi g [0, a - 1, b - 2] + P.psi g [0, a, b - 3] := by
  change zeroDescendants P g 4 [a, b] = _
  rw [zeroDescendants_pair_step_stable P g 3 (by unfold Stable; omega)]
  simp only [zeroDescendants_pair_step_stable P g 2 (by unfold Stable; omega),
    zeroDescendants_pair_step_stable P g 1 (by unfold Stable; omega)]
  norm_num only [zeroDescendants, List.replicate_one, List.singleton_append]
  ring_nf

lemma firstKdVSeparating_pair_twice (P : PsiTheory) (g : ℕ) (a b : ℤ) :
    firstKdVSeparating P g [a, b] =
      2 * ∑ j ∈ Finset.range (g + 1), P.psi j [0, 0, a] * P.psi (g - j) [0, 0, b] := by
  rw [firstKdVSeparating_pair, Finset.sum_add_distrib]
  have hflip : (∑ j ∈ Finset.range (g + 1),
      P.psi j [0, 0, b] * P.psi (g - j) [0, 0, a]) =
      ∑ j ∈ Finset.range (g + 1), P.psi j [0, 0, a] * P.psi (g - j) [0, 0, b] := by
    calc
      _ = ∑ j ∈ Finset.range (g + 1),
          P.psi (g - j) [0, 0, a] * P.psi (g - (g - j)) [0, 0, b] := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjg : j ≤ g := by have := Finset.mem_range.mp hj; omega
        rw [Nat.sub_sub_self hjg, mul_comm]
      _ = _ := by
        simpa using Finset.sum_range_reflect
          (fun j => P.psi j [0, 0, a] * P.psi (g - j) [0, 0, b]) (g + 1)
  rw [hflip]
  ring

/-- The all-genus stable three-point form, ready for polynomial assembly. -/
theorem psi_oneZero_pair_kdv (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 * (g : ℝ) + 1) * P.psi g [0, a, b] =
      (P.psi (g - 1) [0, a - 3, b] + 3 * P.psi (g - 1) [0, a - 2, b - 1] +
       3 * P.psi (g - 1) [0, a - 1, b - 2] + P.psi (g - 1) [0, a, b - 3]) / 12 +
      ∑ j ∈ Finset.range (g + 1), P.psi j [0, 0, a] * P.psi (g - j) [0, 0, b] := by
  have h := External.integrated_first_kdv P g hg [a, b] (by simpa using And.intro ha hb)
  change (2 * (g : ℝ) + ([a, b] : List ℤ).length - 1) * P.psi g [0, a, b] =
    P.psi (g - 1) [0, 0, 0, 0, a, b] / 12 + (1 / 2 : ℝ) * firstKdVSeparating P g [a, b] at h
  rw [psi_fourZeros_pair_to_one, firstKdVSeparating_pair_twice] at h
  norm_num only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat] at h
  convert h using 1 <;> ring

end WP
