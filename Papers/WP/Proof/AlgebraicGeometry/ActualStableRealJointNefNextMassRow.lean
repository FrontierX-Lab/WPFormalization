import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMass

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- Mass of all positive-degree insertions in a regular background. -/
theorem normalized_mass (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length)
    {m : ℕ} (hm : deficit g d = m) :
    (m : ℝ) * normalized P g d 0 =
      ∑ j ∈ Finset.range (m + 1), (-(j : ℝ) * shiftedKernel j) *
        ((Real.pi ^ 2 / 2) ^ j * normalized P g ((j + 1) :: d) 0) := by
  let t : Fin m → ℝ := fun i =>
    (-(iteratedDeriv (i.val + 2) X ((0 : ℝ) : ℂ)).re) * r 0 ^ (i.val + 1) / a 0
  have hc : (0 : ℝ) ∈ Set.Ico 0 y₀ := ⟨le_rfl, y₀_pos⟩
  have he := finiteBackgroundAmplitude_normalized_interior_of_le P g d 0 hc hs hd m m hm.le hm.le
  rw [hm] at he
  rw [← he, background_mass, Finset.sum_range_succ']
  simp only [Nat.cast_zero, neg_zero, zero_mul, add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hd' : dimension g (d.length + 1) = dimension g d.length + 1 := by
    unfold Stable at hs
    unfold dimension
    omega
  have hdeg : ((i.val + 2) :: d).sum ≤ dimension g ((i.val + 2) :: d).length := by
    unfold deficit at hm
    simp only [List.sum_cons, List.length_cons, hd']
    omega
  have ht : deficit g ((i.val + 2) :: d) = m - (i.val + 1) := by
    unfold deficit at hm
    simp only [deficit, List.sum_cons, List.length_cons, hd']
    omega
  have hle : deficit g ((i.val + 2) :: d) ≤ m := by omega
  have h' := finiteBackgroundAmplitude_normalized_interior_of_le P g ((i.val + 2) :: d)
    0 hc (by simp [Stable] at hs ⊢; omega) hdeg m m hle hle
  rw [ht, List.map_cons, Int.ofNat_eq_natCast] at h'
  have hx : t i / (oddFactorial (i.val + 2) : ℝ) =
      -(Real.pi ^ 2 / 2) ^ (i.val + 1) * shiftedKernel (i.val + 1) := by
    unfold t shiftedKernel rationalKernel
    rw [Complex.ofReal_zero, iteratedDeriv_X_zero_re _ (by omega), r_zero_parameter,
      a_zero, show i.val + 2 = i.val + 1 + 1 by omega,
      Nat.add_sub_cancel, oddFactorial_succ (i.val + 1)]
    push_cast
    field_simp
  rw [h']
  change (((i.val : ℝ) + 1) * t i / oddFactorial (i.val + 2)) * _ = _
  rw [mul_div_assoc, hx, Nat.cast_add, Nat.cast_one]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
