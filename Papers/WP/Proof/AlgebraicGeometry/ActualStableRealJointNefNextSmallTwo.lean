import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextReduced

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External

theorem normalized_kappa_zero (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) :
    normalized P g d 0 = (Real.pi ^ 2 / 2) ^ deficit g d *
      ((d.map (fun k => (oddFactorial k : ℝ))).prod * kappaPsiSum P g d) := by
  have h := mixed_transform P g d hs hd
  unfold mixedBracket at h
  rw [mul_div_cancel_left₀ _ (by positivity)] at h
  simp only [normalized, show (0 : ℝ) ≠ y₀ from y₀_pos.ne, ite_false,
    a_zero, one_pow, one_mul, r_zero_parameter]
  exact congrArg (fun x => (Real.pi ^ 2 / 2) ^ deficit g d * x) h

theorem normalized_two_zero (P : PsiTheory) :
    normalized P 2 [0] 0 = 29 / 3072 * (Real.pi ^ 2 / 2) ^ 4 ∧
    normalized P 2 [1] 0 = 169 / 3840 * (Real.pi ^ 2 / 2) ^ 3 := by
  have hs (n : ℕ) : Stable 2 n := by unfold Stable; omega
  have hd (d : List ℤ) : P.psi 2 (1 :: d) = (2 + (d.length : ℝ)) * P.psi 2 d := by
    rw [P.dilaton 2 d (hs _)]
    norm_num
  have h (k) (hk : k ≤ 4) := OnePoint.exact_row (P.psi 2)
    (fun d => P.string _ _ (hs _)) hd (P.symmetry 2) k hk
  obtain ⟨ha, hb⟩ := And.intro (h 0 (by decide)) (h 1 (by decide))
  norm_num [OnePoint.row, psi_2_4, psi_2_2_3, psi_2_2_2_2, Nat.factorial] at ha hb
  rw [normalized_kappa_zero P 2 [0] (hs _) (by decide),
    normalized_kappa_zero P 2 [1] (hs _) (by decide)]
  change (Real.pi ^ 2 / 2) ^ 4 * (↑(oddFactorial 0) * 1 *
      OnePoint.weightedBackground (P.psi 2) 4) = _ ∧
    (Real.pi ^ 2 / 2) ^ 3 * (↑(oddFactorial 1) * 1 *
      OnePoint.weightedBackground (P.psi 2) 3) = _
  norm_num [show oddFactorial 0 = 1 by decide, show oddFactorial 1 = 3 by decide]
  constructor
  · linear_combination (Real.pi ^ 2 / 2) ^ 4 / 24 * ha
  linear_combination (Real.pi ^ 2 / 2) ^ 3 / 2 * hb

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
