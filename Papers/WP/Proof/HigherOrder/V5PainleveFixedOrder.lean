import Papers.WP.Proof.HigherOrder.V5FixedOrderGammaContour
import Papers.WP.Proof.HigherOrder.PainleveMellin
import Papers.WP.Proof.HigherOrder.PainleveJumpFixedOrder
import Papers.WP.Proof.HigherOrder.PainleveCoefficientBounds

/-! Fixed-order coefficient asymptotics from the mature GIKM fixed-order
jump and actual coefficient contour only. No CCH/Borel or growing-order G1
jump estimate is used, assumed, or externalized. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set MeasureTheory

theorem painleve_fixed_order_component (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |External.normalizedZeroInstanton g-
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j : ℝ)*
          Real.Gamma (2*(g : ℝ)-1/2-(j : ℝ))/Real.Gamma (2*(g : ℝ)-1/2)| ≤
            C/(g : ℝ)^(K+1) := by
  obtain ⟨G⟩ := External.PainleveAnalytic.exists_gikm_data
  obtain ⟨Cj, R, hCj, _hR, hjump⟩ := normalizedPainleveJump_fixed_order G K
  obtain ⟨ρ, hρ, hRρ⟩ := painleve_contour_radius_above G R
  obtain ⟨C₀, D, hC₀, hD, hcircle⟩ := painleve_real_mellin_contour G ρ hρ
  have hρpos : 0 < ρ := G.contour_radius_pos.trans_le hρ
  have ha : 0 ≤ External.painleveAction*ρ^(5/2 : ℝ) :=
    (mul_pos Analysis.painleveAction_positive (Real.rpow_pos_of_pos hρpos _)).le
  have hj (ξ : ℝ) (hξ : ξ ∈ Ioi (External.painleveAction*ρ^(5/2 : ℝ))) :
      |realNormalizedPainleveJump G ξ-
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j : ℝ)/ξ^j| ≤
          Cj*(1 : ℝ)^(K+1)*((K+1).factorial : ℝ)/ξ^(K+1) := by
    have hcoerce :
        (((∑ j ∈ Finset.range (K+1), (jumpCoefficient j : ℝ)/ξ^j) : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (K+1), ((jumpCoefficient j : ℝ) : ℂ)/(ξ : ℂ)^j := by
      push_cast
      rfl
    have hreal : |realNormalizedPainleveJump G ξ-
        ∑ j ∈ Finset.range (K+1), (jumpCoefficient j : ℝ)/ξ^j| ≤
        ‖normalizedPainleveJump G ξ-
          ∑ j ∈ Finset.range (K+1), ((jumpCoefficient j : ℝ) : ℂ)/(ξ : ℂ)^j‖ := by
      rw [←hcoerce]
      simpa only [realNormalizedPainleveJump, Complex.sub_re, Complex.ofReal_re] using
        Complex.abs_re_le_norm (normalizedPainleveJump G ξ-
          (((∑ j ∈ Finset.range (K+1), (jumpCoefficient j : ℝ)/ξ^j) : ℝ) : ℂ))
    have he := hreal.trans (hjump ξ (hRρ.trans hξ.le))
    have hfac : (1 : ℝ) ≤ (K+1).factorial := by exact_mod_cast Nat.factorial_pos (K+1)
    apply he.trans
    simpa only [one_pow, mul_one] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfac hCj.le) (pow_nonneg (ha.trans hξ.le) _)
  obtain ⟨C, B, hC, hB, he⟩ := Analysis.V5.gamma_contour_fixed_order_transfer
    External.normalizedZeroInstanton (realNormalizedPainleveJump G) (fun j => (jumpCoefficient j : ℝ))
    (External.painleveAction*ρ^(5/2 : ℝ)) C₀ D Cj 1 1 32 1 (K+1) (by omega)
    ha hC₀.le hD.le hCj.le zero_le_one zero_le_one (by norm_num)
    (painleve_real_jump_aestronglyMeasurable G ρ hρ)
    (fun j => by simpa only [one_mul] using jumpCoefficient_real_factorial_bound j)
    hj (fun g hg => (hcircle g hg).2)
  refine ⟨C*B^(K+1)*((K+1).factorial : ℝ), by positivity, max 3 (2*(K+1)), by omega, ?_⟩
  intro g hg
  have ht := he g ((le_max_left _ _).trans hg) ((le_max_right _ _).trans hg)
  simpa only [Finset.sum_div, inv_pow, div_eq_mul_inv, Finset.sum_mul] using ht

end WP.HigherOrder.V5
