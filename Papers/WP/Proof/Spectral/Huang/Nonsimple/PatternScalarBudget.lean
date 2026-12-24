import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelOrders

noncomputable section
namespace WP.V5.Spectral.RetainedProof

lemma pattern_scalar_budget (c C ρ k:ℕ)(hc:1 ≤ c)(hC:c+8 ≤ C)(hρ:1 ≤ ρ)(hk:k ≤ ρ+1) :
    ((k+1:ℕ):ℝ)^(2*k)*((c*ρ:ℕ):ℝ)^(c*ρ) ≤ ((C*ρ:ℕ):ℝ)^(C*ρ) := by
  have hbase : ((c*ρ:ℕ):ℝ) ≤ ((C*ρ:ℕ):ℝ) := by exact_mod_cast (show c*ρ ≤ C*ρ by nlinarith)
  have hkbase : ((k+1:ℕ):ℝ) ≤ ((C*ρ:ℕ):ℝ) := by exact_mod_cast (show k+1 ≤ C*ρ by nlinarith)
  have hbig : (1:ℝ) ≤ ((C*ρ:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ C*ρ by nlinarith)
  calc
    _ ≤ ((C*ρ:ℕ):ℝ)^(2*k)*((C*ρ:ℕ):ℝ)^(c*ρ) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hkbase _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _)
        (by positivity) (by positivity)
    _ = ((C*ρ:ℕ):ℝ)^(2*k+c*ρ) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hbig (by nlinarith)

end WP.V5.Spectral.RetainedProof
