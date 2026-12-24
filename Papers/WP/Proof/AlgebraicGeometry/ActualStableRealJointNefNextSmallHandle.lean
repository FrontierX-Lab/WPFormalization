import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSmallTwo

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem normalized_two_handle (P : PsiTheory) :
    normalized P 2 [1, 0] 0 = 1085 / 4608 * (Real.pi ^ 2 / 2) ^ 4 := by
  have hs (n : ℕ) : Stable 2 n := by unfold Stable; omega
  have hd (d : List ℤ) : P.psi 2 (1 :: d) = (2 + (d.length : ℝ)) * P.psi 2 d := by
    rw [P.dilaton 2 d (hs _)]
    norm_num
  have hz (d : List ℤ) := P.string 2 d (hs _)
  let ψ := P.psi 2
  have h32 : ψ [3, 2] = ψ [2, 3] := P.symmetry _ _ _ (by decide)
  have h21 : ψ [2, 1, 3] = ψ [1, 2, 3] := P.symmetry _ _ _ (by decide)
  have h211 : ψ [2, 1, 2, 2] = ψ [1, 2, 2, 2] := P.symmetry _ _ _ (by decide)
  have h221 : ψ [2, 2, 1, 2] = ψ [1, 2, 2, 2] := P.symmetry _ _ _ (by decide)
  have h222 : ψ [2, 2, 2, 1] = ψ [1, 2, 2, 2] := P.symmetry _ _ _ (by decide)
  unfold ψ at h32 h21 h211 h221 h222
  have hw := OnePoint.weight_4 (fun d => P.psi 2 (1 :: d))
  simp only [hd] at hw
  rw [hz, hz, hz, hz, hz] at hw
  norm_num [Finset.sum_range_succ, h32, h21, h211, h221, h222, hd, Nat.factorial,
    psi_2_4, psi_2_2_3, psi_2_2_2_2] at hw
  rw [normalized_kappa_zero P 2 [1, 0] (hs _) (by decide)]
  change (Real.pi ^ 2 / 2) ^ 4 * (↑(oddFactorial 1) * (↑(oddFactorial 0) * 1) *
    OnePoint.weightedBackground (fun d => P.psi 2 (1 :: d)) 4) = _
  norm_num [hd, show oddFactorial 0 = 1 by decide, show oddFactorial 1 = 3 by decide]
  linear_combination (Real.pi ^ 2 / 2) ^ 4 / 8 * hw

theorem genus_three_shell (P : PsiTheory) :
    normalizedChildren P 3 3 [] 0 = 87911 / 368640 * (Real.pi ^ 2 / 2) ^ 4 := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hX : (iteratedDeriv 2 X 0).re = -1 := by
    rw [iteratedDeriv_X_zero_re 2 (by norm_num)]
    norm_num
  have h₁ : normalized P 1 [0] 0 = Real.pi ^ 2 / 48 := by
    rw [(initial_amplitudes P 0 hc).2.2, theta_one 0 ⟨le_rfl, y₀_pos⟩,
      Complex.ofReal_zero, hX, r_zero_parameter, a_zero]
    ring
  have hs : normalized P 2 [0, 1] 0 = normalized P 2 [1, 0] 0 :=
    normalized_perm P _ (List.Perm.swap _ _ []) _
  obtain ⟨ha, hb⟩ := normalized_two_zero P
  norm_num [normalizedChildren, selected, Finset.sum_range_succ, hs, normalized_two_handle,
    normalized_unstable P 0 [0] 0 (by simp [Stable]), normalized_unstable P 0 [1] 0
      (by simp [Stable]), ha, hb, h₁, (initial_amplitudes P 0 hc).2.1]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
