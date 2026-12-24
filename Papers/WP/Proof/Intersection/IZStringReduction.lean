import Papers.WP.Proof.Intersection.IZIntersectionCoefficients

/-! String/dilaton reductions preserving the exceptional genus-one base. -/
noncomputable section
namespace WP

/-- Factorial normalization removes the number of identical degree-two
insertions in the string equation. -/
theorem iz_zero_twos_normalized_step (P : PsiTheory) (g p m : ℕ)
    (hs : Stable g (p + m)) :
    P.psi g (List.replicate (p + 1) 0 ++ List.replicate (m + 1) 2) /
        ((m + 1).factorial : ℝ) =
      (2 * (g : ℝ) - 2 + p + m) *
        (P.psi g (List.replicate p 0 ++ List.replicate m 2) / (m.factorial : ℝ)) := by
  rw [psi_zeros_twos_step_of_stable P g p m hs, Nat.factorial_succ]
  push_cast
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

/-- The integrated KdV left side equals the two-zero coefficient after division
by the labelled tail factorial. -/
theorem iz_kdv_left (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    (2 * (g : ℝ) + ((3 * g - 2 : ℕ) : ℝ) - 1) *
      P.psi g (0 :: List.replicate (3 * g - 2) 2) / ((3 * g - 2).factorial : ℝ) =
      izIntersectionCoefficient P g := by
  have h := iz_zero_twos_normalized_step P g 1 (3 * g - 2) (by unfold Stable; omega)
  have hn : (3 * g - 2) + 1 = 3 * g - 1 := by omega
  rw [hn] at h
  simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append] at h
  unfold izIntersectionCoefficient
  simpa only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append,
    Nat.cast_one, mul_div_assoc, show 2 * (g : ℝ) - 2 + 1 + ((3 * g - 2 : ℕ) : ℝ) =
      2 * (g : ℝ) + ((3 * g - 2 : ℕ) : ℝ) - 1 by ring] using h.symm

/-- The two required string steps for the nonseparating term stay stable even
when the lower genus is one. -/
theorem iz_kdv_nonseparating (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    P.psi (g - 1) (List.replicate 4 0 ++ List.replicate (3 * g - 2) 2) /
      ((3 * g - 2).factorial : ℝ) =
      (5 * (g : ℝ) - 4) * (5 * (g : ℝ) - 6) * izIntersectionCoefficient P (g - 1) := by
  let m := 3 * g - 4
  have hm : 3 * g - 2 = m + 2 := by dsimp [m]; omega
  have hm' : 3 * (g - 1) - 1 = m := by dsimp [m]; omega
  have h1 := iz_zero_twos_normalized_step P (g - 1) 3 (m + 1) (by unfold Stable; omega)
  have h2 := iz_zero_twos_normalized_step P (g - 1) 2 m (by unfold Stable; omega)
  rw [hm]
  change P.psi (g - 1) (List.replicate (3 + 1) 0 ++ List.replicate ((m + 1) + 1) 2) /
    (((m + 1) + 1).factorial : ℝ) = _
  rw [h1, h2]
  unfold izIntersectionCoefficient
  rw [hm']
  have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hmR : (m : ℝ) = 3 * (g : ℝ) - 4 := by dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast
  rw [hcast, hmR]
  ring

end WP
