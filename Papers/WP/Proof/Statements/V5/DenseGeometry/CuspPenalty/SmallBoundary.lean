import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.ExceptionalScale

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry

theorem cusp_penalty_small_boundary_scalar_proved :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ,
      g₀ ≤ g → K * (g : ℝ) ≤ (n : ℝ) → ∀ u : ℝ, 0 ≤ u →
      (n : ℝ) * parentSigma g n * Real.rpow (denseEpsilon g n) (5 / 2 : ℝ) *
        u ^ 2 / (2 * (g : ℝ) - 2) ^ 2 ≤ C * u ^ 2 / Real.sqrt (n : ℝ) := by
  obtain ⟨K,hK,hmaster⟩ := ExceptionalBridge.uniform_master 1 zero_lt_one
  refine ⟨16,K,by norm_num,hK,2,?_⟩
  intro g n hg hn u _hu
  obtain ⟨hn2,_hε,_hε1,_hτ,hm⟩ := hmaster g n hg hn
  have hnp : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hroot : 0<Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnp
  have hgR : (2 : ℝ)≤g := by exact_mod_cast hg
  have hH : 0<2*(g : ℝ)-2 := by linarith
  have hden : (g : ℝ)^2≤(2*(g : ℝ)-2)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  apply (le_div_iff₀ hroot).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hH)).mpr
  calc
    _ = ((n : ℝ)*parentSigma g n*Real.sqrt (n : ℝ)*Real.rpow (denseEpsilon g n) (5/2 : ℝ))*u^2 := by ring
    _ ≤ (16*(g : ℝ)^2)*u^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg u)
    _ = (16*u^2)*(g : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

end WP.V5.DenseGeometry
