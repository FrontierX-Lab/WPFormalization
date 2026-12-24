import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassOriginal

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem insertion_second : correctionKernel 2 = 8 / 945 := by
  have h : rationalTheta 0 = 1 := by
    simpa [rationalKernel_zero] using rational_convolution 0
  have h' : rationalTheta 1 = 1 / 3 := by
    have hr := rational_convolution 1
    norm_num [Finset.sum_range_succ, h, rationalKernel, show oddFactorial 0 = 1 by decide,
      show oddFactorial 1 = 3 by decide] at hr
    linarith
  have h'' : rationalTheta 2 = 7 / 90 := by
    have hr := rational_convolution 2
    norm_num [Finset.sum_range_succ, h, h', rationalKernel, show oddFactorial 0 = 1 by decide,
      show oddFactorial 1 = 3 by decide, show oddFactorial 2 = 15 by decide] at hr
    linarith
  norm_num [correctionKernel, shiftedRow, Finset.sum_range_succ,
    shiftedKernel, rationalKernel, h, h', h'', show oddFactorial 0 = 1 by decide,
    show oddFactorial 1 = 3 by decide, show oddFactorial 2 = 15 by decide]

theorem two_mass_bound (P : PsiTheory) (g : ℕ) (d : List ℕ) (hs : Stable g d.length)
    (hd : d.sum + 2 ≤ dimension g d.length) :
    13 / 40 * normalizedChildren P g 2 (d.map Int.ofNat) 0 +
    3 / 10 * normalizedChildren P g 3 (d.map Int.ofNat) 0 ≤
      (deficit g d : ℝ) * normalized P g d 0 := by
  rw [positive_mass P g d hs (by omega) rfl]
  let m := deficit g d - 2
  have he : deficit g d = m + 1 + 1 := by unfold m deficit; omega
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hpos (p) : 0 ≤ normalizedChildren P g p (d.map Int.ofNat) 0 :=
    normalizedChildren_nonneg_step P g _ _
      (by unfold Stable at hs; simp only [complexity, List.length_map]; omega)
      (by intro a ha; obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; exact Int.natCast_nonneg j)
      0 hc
  rw [he, Finset.sum_range_succ', Finset.sum_range_succ', insertion_first, insertion_second,
    add_comm (13 / 40 * _)]
  apply add_le_add
  · apply le_add_of_nonneg_of_le
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (correction_nonneg _)) (by positivity)) (hpos _)
    apply mul_le_mul_of_nonneg_right _ (hpos _)
    have h : 98 / 10 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
    norm_num
    nlinarith [sq_nonneg (Real.pi ^ 2 - 98 / 10)]
  apply mul_le_mul_of_nonneg_right _ (hpos _)
  nlinarith [Real.pi_gt_d4]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
