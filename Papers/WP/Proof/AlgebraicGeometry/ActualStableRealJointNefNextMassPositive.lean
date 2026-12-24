import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassKernel

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- Every nonempty regular profile admits a second, positive recursion
in which the left side is weighted by the full deficit. -/
theorem positive_mass (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length)
    {m : ℕ} (hm : deficit g d = m) :
    (m : ℝ) * normalized P g d 0 =
      ∑ i ∈ Finset.range m,
        (3 / 2 * correctionKernel (i + 1) * (Real.pi ^ 2 / 2) ^ (i + 1)) *
        normalizedChildren P g (i + 2) (d.map Int.ofNat) 0 := by
  let W := scaledChild P g d
  let r := Real.pi ^ 2 / 2
  have he : d.sum + m = dimension g d.length := by unfold deficit at hm; omega
  have hd' : dimension g (d.length + 1) = dimension g d.length + 1 := by
    unfold Stable at hs
    unfold dimension
    omega
  have hs' : Stable g (d.length + 1) := by unfold Stable at *; omega
  have ht (j : ℕ) (hj : j ≤ m) :
      r ^ j * normalized P g ((j + 1) :: d) 0 = r ^ m * forwardRow W (m - j) := by
    have hdeg : j + 1 + d.sum + (m - j) = dimension g (d.length + 1) := by omega
    have hh : 2 ≤ complexity g (d.length + 1) := by
      unfold Stable at hs
      unfold complexity
      omega
    have hi : deficit g ((j + 1) :: d) = m - j := by
      simp only [deficit, List.length_cons, List.sum_cons]
      omega
    unfold W
    rw [normalized_kappa_zero P g ((j + 1) :: d) hs'
        (by simp only [List.sum_cons, List.length_cons]; omega),
      hi, scaled_forward P d (j + 1) (m - j) hh hdeg, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    rfl
  rw [normalized_mass P g d hs hd hm]
  calc
    _ = r ^ m * (∑ j ∈ Finset.range (m + 1), (-(j : ℝ) * shiftedKernel j) *
        forwardRow W (m - j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ht j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      ring
    _ = _ := by
      rw [insertion_kernel, insertion_expansion, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      have hr' : r ^ m = r ^ (i + 1) * r ^ (m - (i + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have he' : dimension g (d.length + 1) - d.sum - (m - (i + 1)) = i + 2 := by omega
      unfold W
      rw [hr', scaledChild, he']
      unfold r
      field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
