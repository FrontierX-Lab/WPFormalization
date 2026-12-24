import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassPositive

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem insertion_first : correctionKernel 1 = 2 / 45 := by
  have h : rationalTheta 0 = 1 := by
    simpa [rationalKernel_zero] using rational_convolution 0
  have h' : rationalTheta 1 = 1 / 3 := by
    have hr := rational_convolution 1
    norm_num [Finset.sum_range_succ, h, rationalKernel, show oddFactorial 0 = 1 by decide,
      show oddFactorial 1 = 3 by decide] at hr
    linarith
  norm_num [correctionKernel, shiftedRow, Finset.sum_range_succ,
    shiftedKernel, rationalKernel, h, h', show oddFactorial 0 = 1 by decide,
    show oddFactorial 1 = 3 by decide]

theorem first_mass_bound (P : PsiTheory) (g : ℕ) (d : List ℕ) (hs : Stable g d.length)
    (hd : d.sum < dimension g d.length) :
    Real.pi ^ 2 / 30 * normalizedChildren P g 2 (d.map Int.ofNat) 0 ≤
      (deficit g d : ℝ) * normalized P g d 0 := by
  rw [positive_mass P g d hs hd.le rfl]
  have hp : 0 ∈ Finset.range (deficit g d) := Finset.mem_range.mpr (by unfold deficit; omega)
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  apply le_trans _ (Finset.single_le_sum _ hp)
  · rw [insertion_first]
    apply le_of_eq
    ring
  intro i _
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (correction_nonneg _))
    (by positivity)) (normalizedChildren_nonneg_step P g _ _
      (by unfold Stable at hs; simp only [complexity, List.length_map]; omega)
      (by intro a ha; obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; exact Int.natCast_nonneg j)
      0 hc)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
