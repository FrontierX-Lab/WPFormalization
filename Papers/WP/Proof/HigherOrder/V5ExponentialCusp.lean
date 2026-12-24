import Papers.WP.Proof.HigherOrder.V5ExponentialLinearKernel

/-! The genuine dilaton coefficient functional in the exponential degree norm. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_cuspSeries_exponential_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖ComplexCanonical.bCoeff R z (l + 1)‖ ≤ K / ρ ^ l) →
      ∀ (σ S : ℝ) (n : ℕ), 0 ≤ σ → σ ≤ σ₁ → (n : ℝ) ≤ S →
      ∀ (profiles : List ℕ → PowerSeries ℂ) (e : WP.HigherOrder.Series),
      (∀ i : ℕ, 0 ≤ PowerSeries.coeff i e) → ∀ p : ℕ,
      (∀ i : ℕ, i ≤ n → ∀ l : ℕ,
        ‖PowerSeries.coeff i (profiles ((l + 1) :: List.replicate p 0))‖ ≤
          S ^ i * PowerSeries.coeff i e * Real.exp (σ * (l + 1 : ℕ))) →
      ‖PowerSeries.coeff n (ComplexCanonical.cuspSeries R z profiles p)‖ ≤
        C₀ * ‖(ComplexCanonical.kernelA R z)⁻¹‖ * S ^ n *
          PowerSeries.coeff n ((PowerSeries.exp ℝ) * e) * Real.exp σ₁ := by
  obtain ⟨C₀, hC₀, hop⟩ := exponential_coefficient_sum_bound hρ hgap hK 0
  refine ⟨C₀, hC₀, ?_⟩
  intro R z hw σ S n hσ0 hσ hS profiles e he p hprofile
  have hS0 : 0 ≤ S := (Nat.cast_nonneg n).trans hS
  have hE := coeff_mul_nonneg exp_coeff_nonneg he
  let L : ℕ → PowerSeries ℂ := fun l => ComplexCanonical.complexityShift (-1)
    (profiles ((l + 1) :: List.replicate p 0))
  have hL (l : ℕ) : ‖PowerSeries.coeff n (L l)‖ ≤
      (S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * e)) * ((l : ℝ) + 1) ^ 0 *
        Real.exp (σ * (1 + l : ℕ)) := by
    have hb := complex_shift_single_weight_degree_majorant (-1) S (Real.exp (σ * (l + 1 : ℕ)))
      _ e n n le_rfl (by norm_num) hS (Real.exp_pos _).le he (fun i hi => hprofile i hi l)
    simpa only [pow_zero, mul_one, Nat.add_comm] using hb
  have hb := (hop (fun l => ComplexCanonical.bCoeff R z (l + 1)) hw σ hσ 1 n
    (S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * e))
    (mul_nonneg (pow_nonneg hS0 _) (hE n)) L
    (by intro l; simpa only [Nat.cast_add, Nat.cast_one] using hL l)).2
  unfold ComplexCanonical.cuspSeries
  rw [PowerSeries.coeff_C_mul, norm_mul]
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
  have hs : Real.exp (σ * (1 : ℕ)) ≤ Real.exp σ₁ := by simpa using Real.exp_le_exp.mpr hσ
  calc
    _ = (‖(ComplexCanonical.kernelA R z)⁻¹‖ * (C₀ * S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * e))) *
        Real.exp (σ * (1 : ℕ)) := by ring
    _ ≤ (‖(ComplexCanonical.kernelA R z)⁻¹‖ * (C₀ * S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * e))) *
        Real.exp σ₁ := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (norm_nonneg ((ComplexCanonical.kernelA R z)⁻¹))
        (mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hS0 _)) (hE n)))
    _ = _ := by ring

#print axioms actual_cuspSeries_exponential_majorant

end WP.HigherOrder.V5
