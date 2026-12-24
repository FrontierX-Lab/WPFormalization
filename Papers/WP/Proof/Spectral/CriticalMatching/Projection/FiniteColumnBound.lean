import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalProjection

theorem euclidean_sum_norm_le {k : ℕ} (a : EuclideanSpace ℂ (Fin k)) :
    ∑ i, ‖a i‖ ≤ Real.sqrt k * ‖a‖ := by
  have hcs : (∑ i, ‖a i‖)^2 ≤ (∑ i, ‖a i‖^2) * (k : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun _ => (1 : ℝ))
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  simpa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k),PiLp.norm_sq_eq_of_L2,mul_comm] using hcs

/-- The exact square-root-of-k column budget in the original Euclidean norm.
The zero-dimensional case is included without replacing k by max(k,1). -/
theorem norm_euclidean_sum_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {k : ℕ} (v : Fin k → H) (ρ : ℝ) (hρ : 0 ≤ ρ) (hv : ∀ i, ‖v i‖ ≤ ρ)
    (a : EuclideanSpace ℂ (Fin k)) :
    ‖∑ i, (a i) • v i‖ ≤ (Real.sqrt k * ρ) * ‖a‖ := by
  calc
    ‖∑ i, (a i) • v i‖ ≤ ∑ i, ‖(a i) • v i‖ := norm_sum_le _ _
    _ = ∑ i, ‖a i‖ * ‖v i‖ := by simp only [norm_smul]
    _ ≤ ∑ i, ‖a i‖ * ρ := by gcongr with i; exact hv i
    _ = (∑ i, ‖a i‖) * ρ := by rw [Finset.sum_mul]
    _ ≤ (Real.sqrt k * ‖a‖) * ρ := mul_le_mul_of_nonneg_right (euclidean_sum_norm_le a) hρ
    _ = (Real.sqrt k * ρ) * ‖a‖ := by ring

end WP.V5.Stage1.CriticalProjection
