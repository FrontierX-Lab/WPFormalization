import Papers.WP.Proof.Intersection.Finite

/-! Actual all-degree-two intersection coefficients, with the two-zero
normalization adapted to the first integrated KdV equation. -/
noncomputable section
namespace WP

theorem psi_zeros_twos_step_of_stable (P : PsiTheory) (g p m : ℕ) (hstable : Stable g (p + m)) :
    P.psi g (List.replicate (p+1) 0 ++ List.replicate (m+1) 2) =
      (m+1 : ℝ) * (2*(g : ℝ)-2+p+m) *
        P.psi g (List.replicate p 0 ++ List.replicate m 2) := by
  let d : List ℤ := List.replicate p 0 ++ List.replicate (m+1) 2
  have hdlen : d.length = p + (m+1) := by simp [d]
  have hst : Stable g d.length := by unfold Stable at *; omega
  have hs := P.string g d hst
  have hleft : 0 :: d = List.replicate (p+1) 0 ++ List.replicate (m+1) 2 := by
    simp [d, List.replicate_succ]
  rw [hleft, hdlen, Finset.sum_range_add] at hs
  have hz : ∑ j ∈ Finset.range p, P.psi g (d.set j (d[j]!-1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjp : j < p := Finset.mem_range.mp hj
    have hget : d[j]! = 0 := by
      apply List.getElem!_of_getElem?
      change (List.replicate p (0 : ℤ) ++ List.replicate (m+1) 2)[j]? = some 0
      rw [List.getElem?_append_left (by simpa using hjp)]
      simp [hjp]
    rw [hget]
    norm_num
    exact psi_set_negative P g d j (by omega)
  rw [hz, zero_add] at hs
  have hmterm : ∀ j ∈ Finset.range (m+1),
      P.psi g (d.set (p+j) (d[p+j]!-1)) =
        (2*(g : ℝ)-2+p+m) * P.psi g (List.replicate p 0 ++ List.replicate m 2) := by
    intro j hj
    have hjm : j < m+1 := Finset.mem_range.mp hj
    have hidx : p+j < d.length := by omega
    have hget : d[p+j]! = 2 := by
      apply List.getElem!_of_getElem?
      change (List.replicate p (0 : ℤ) ++ List.replicate (m+1) 2)[p+j]? = some 2
      rw [List.getElem?_append_right (by simp)]
      simp [hjm]
    have herase : d.eraseIdx (p+j) = List.replicate p 0 ++ List.replicate m 2 := by
      rw [List.eraseIdx_append_of_length_le (by simp)]
      simp [List.eraseIdx_replicate, hjm]
    have hp := List.set_perm_cons_eraseIdx hidx (1 : ℤ)
    rw [hget]
    norm_num
    rw [P.symmetry g _ _ hp, herase, P.dilaton]
    · simp only [List.length_append, List.length_replicate, Nat.cast_add]
      ring
    · simpa only [List.length_append, List.length_replicate] using hstable
  rw [Finset.sum_congr rfl hmterm] at hs
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using hs


/-- Actual two-zero, all-degree-two intersection coefficient. The genus-zero
value is irrelevant; all identifications below use genus at least one. -/
def izIntersectionCoefficient (P : PsiTheory) (g : ℕ) : ℝ :=
  P.psi g (List.replicate 2 0 ++ List.replicate (3 * g - 1) 2) /
    ((3 * g - 1).factorial : ℝ)

theorem izIntersectionCoefficient_one (P : PsiTheory) :
    izIntersectionCoefficient P 1 = 1 / 12 := by
  have h := psi_zeros_twos_step_of_stable P 1 1 1 (by norm_num [Stable])
  norm_num [List.replicate_succ, psi_1_0_2 P] at h
  norm_num [izIntersectionCoefficient, List.replicate_succ, h]

/-- Two applications of string and dilaton recover the exact IZ denominator. -/
theorem izIntersectionCoefficient_eq_pure (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g) :
    izIntersectionCoefficient P g =
      (((5 * g - 5 : ℕ) : ℝ) * ((5 * g - 3 : ℕ) : ℝ)) *
        pure P g (List.replicate (3 * g - 3) 2) / ((3 * g - 3).factorial : ℝ) := by
  let m := 3 * g - 3
  have hn : 3 * g - 1 = m + 2 := by dsimp [m]; omega
  have hs1 := psi_zeros_twos_step P g 1 (m + 1) hg
  have hs0 := psi_zeros_twos_step P g 0 m hg
  unfold izIntersectionCoefficient
  rw [hn]
  change P.psi g (List.replicate (1 + 1) 0 ++ List.replicate ((m + 1) + 1) 2) /
    ((m + 2).factorial : ℝ) = _
  rw [hs1, hs0]
  simp only [List.replicate_zero, List.nil_append]
  have hfac : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hm : (m : ℝ) = 3 * (g : ℝ) - 3 := by dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc1 : ((5 * g - 5 : ℕ) : ℝ) = 5 * (g : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc2 : ((5 * g - 3 : ℕ) : ℝ) = 5 * (g : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [pure, List.map_replicate, Int.ofNat_eq_natCast, Nat.cast_ofNat]
  change _ = (((5 * g - 5 : ℕ) : ℝ) * ((5 * g - 3 : ℕ) : ℝ)) *
    P.psi g (List.replicate m 2) / (m.factorial : ℝ)
  rw [hfac, hc1, hc2]
  push_cast
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp
  rw [hm]
  ring

end WP
