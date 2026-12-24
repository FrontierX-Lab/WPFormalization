import Papers.WP.Proof.HigherOrder.PainleveJumpDefinitions
import Papers.WP.Proof.Analysis.PainleveNormalization

/-! The original fixed leading GIKM jump, expressed in the actual positive
Boutroux coordinate. Only the registered leading field is used. -/
noncomputable section
namespace WP.HigherOrder

private theorem leading_coordinate_action (ξ : ℝ) (hξ : 0 < ξ) :
    External.painleveAction * Real.rpow (painleveJumpCoordinate ξ) (5/4 : ℝ) = ξ := by
  unfold painleveJumpCoordinate
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul (div_pos hξ Analysis.painleveAction_positive).le]
  norm_num
  field_simp [Analysis.painleveAction_positive.ne']

private theorem leading_coordinate_inverse (ξ : ℝ) (hξ : 0 < ξ) :
    Real.rpow (painleveJumpCoordinate ξ) (-5/4 : ℝ) = External.painleveAction / ξ := by
  unfold painleveJumpCoordinate
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul (div_pos hξ Analysis.painleveAction_positive).le]
  norm_num [Real.rpow_neg_one, inv_div]

/-- The exact fixed Stokes normalization in the GIKM package gives a first
inverse-power error for the actual real normalized jump. -/
theorem realNormalizedPainleveJump_leading (G : External.PainleveAnalytic.GIKMData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ξ : ℝ, R ≤ ξ →
      |realNormalizedPainleveJump G ξ - 1| ≤ C / ξ := by
  obtain ⟨C, T, hC, hT, hjump⟩ := G.fixed_leading_jump
  let R := External.painleveAction * Real.rpow T (5/4 : ℝ)
  have hA := Analysis.painleveAction_positive
  have hR : 0 < R := mul_pos hA (Real.rpow_pos_of_pos hT _)
  refine ⟨C * External.painleveAction, R, mul_pos hC hA, hR, ?_⟩
  intro ξ hξ
  have hξpos : 0 < ξ := hR.trans_le hξ
  have hbase : Real.rpow T (5/4 : ℝ) ≤ ξ / External.painleveAction := by
    apply (le_div_iff₀ hA).mpr
    simpa only [R, mul_comm] using hξ
  have hZ : T ≤ painleveJumpCoordinate ξ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hT.le _) hbase (by norm_num : (0 : ℝ) ≤ 4/5)
    rw [← Real.rpow_mul hT.le] at h
    norm_num at h
    exact h
  have h := hjump (painleveJumpCoordinate ξ) hZ
  change ‖(G.u 1 (painleveJumpCoordinate ξ : ℂ) - G.u 0 (painleveJumpCoordinate ξ : ℂ)) /
    (-External.PainleveAnalytic.S₁ * Complex.exp (-((External.painleveAction *
      Real.rpow (painleveJumpCoordinate ξ) (5/4 : ℝ) : ℝ) : ℂ)) *
      (Real.rpow (painleveJumpCoordinate ξ) (-1/8 : ℝ) : ℂ)) - 1‖ ≤ _ at h
  rw [leading_coordinate_action ξ hξpos, leading_coordinate_inverse ξ hξpos] at h
  change ‖normalizedPainleveJump G ξ - 1‖ ≤ _ at h
  have hre := Complex.abs_re_le_norm (normalizedPainleveJump G ξ - 1)
  have hre' : |realNormalizedPainleveJump G ξ - 1| ≤ ‖normalizedPainleveJump G ξ - 1‖ := by
    simpa only [realNormalizedPainleveJump, Complex.sub_re, Complex.one_re] using hre
  exact hre'.trans (by convert h using 1; ring)

end WP.HigherOrder
