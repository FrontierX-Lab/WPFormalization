import Papers.WP.Proof.Analysis.GammaEndpointErrors

/-! Leading-order Mellin transfer from a single first-order jump estimate.
No higher-order expansion of the jump is assumed. -/
noncomputable section
namespace WP.Analysis
open MeasureTheory Set

lemma gamma_mellin_leading_bound (J : ℝ → ℝ) (a C₁ : ℝ)
    (ha : 0 ≤ a) (hC₁ : 0 ≤ C₁)
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hjump : ∀ t ∈ Ioi a, |J t - 1| ≤ C₁ / t)
    (g : ℕ) (hg : 2 ≤ g) :
    |(∫ t in Ioi a, Real.exp (-t) * t ^ (2 * (g : ℝ) - 1 / 2 - 1) * J t) /
        Real.Gamma (2 * (g : ℝ) - 1 / 2) - 1| ≤ (C₁ + a) / g := by
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  let ν := 2 * (g : ℝ) - 1 / 2
  have hν : 0 < ν := by dsimp [ν]; linarith
  have hν1 : 0 < ν - (1 : ℕ) := by dsimp [ν]; norm_num; linarith
  have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hm := gamma_weighted_polynomial_remainder J (fun _ => 1) a ν C₁ 1
    ha hν1 hC₁ hJ (by simpa using hjump)
  have hl := gamma_weighted_low_polynomial_bound (fun _ => 1) 1 a ν ha hν1
  simp only [Finset.sum_range_one, pow_zero, div_one, Nat.cast_zero, sub_zero,
    one_mul, Nat.cast_one, Nat.sub_zero, pow_one, abs_one, mul_one] at hm hl
  have he :
      |(∫ t in Ioi a, Real.exp (-t) * t ^ (ν - 1) * J t) - Real.Gamma ν| ≤
        (C₁ + a) * Real.Gamma (ν - 1) := by
    calc
      _ ≤ C₁ * Real.Gamma (ν - 1) +
          |∫ t in (0 : ℝ)..a, Real.exp (-t) * t ^ (ν - 1)| := hm
      _ ≤ C₁ * Real.Gamma (ν - 1) + a * Real.Gamma (ν - 1) := add_le_add_right hl _
      _ = _ := by ring
  change |(∫ t in Ioi a, Real.exp (-t) * t ^ (ν - 1) * J t) / Real.Gamma ν - 1| ≤ _
  have hquot (I : ℝ) : I / Real.Gamma ν - 1 = (I - Real.Gamma ν) / Real.Gamma ν := by
    field_simp
  rw [hquot, abs_div, abs_of_pos hG]
  calc
    _ ≤ ((C₁ + a) * Real.Gamma (ν - 1)) / Real.Gamma ν :=
      div_le_div_of_nonneg_right he hG.le
    _ = (C₁ + a) * (Real.Gamma (ν - 1) / Real.Gamma ν) := by ring
    _ ≤ (C₁ + a) * (g : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (add_nonneg hC₁ ha)
      simpa only [Nat.cast_one, pow_one] using
        gamma_painleve_falling_ratio_bound g 1 (by omega) (by omega)
    _ = _ := by rw [div_eq_mul_inv]

lemma gamma_contour_leading_bound (z : ℕ → ℝ) (J : ℝ → ℝ) (a C₀ D C₁ : ℝ)
    (ha : 0 ≤ a) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hC₁ : 0 ≤ C₁)
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hjump : ∀ t ∈ Ioi a, |J t - 1| ≤ C₁ / t)
    (hcircle : ∀ g : ℕ, 1 ≤ g →
      |z g - (∫ t in Ioi a, Real.exp (-t) * t ^ (2 * (g : ℝ) - 1 / 2 - 1) * J t) /
        Real.Gamma (2 * (g : ℝ) - 1 / 2)| ≤ C₀ * D ^ g / Real.Gamma (2 * (g : ℝ) - 1 / 2))
    (g : ℕ) (hg : 2 ≤ g) :
    |z g - 1| ≤ (C₀ * D * Real.exp D + C₁ + a) / g := by
  have hc : C₀ * D ^ g / Real.Gamma (2 * (g : ℝ) - 1 / 2) ≤
      (C₀ * D * Real.exp D) / g := by
    have hb := mul_le_mul_of_nonneg_left
      (gamma_painleve_inner_circle_bound D hD g 1 hg (by omega)) hC₀
    simpa only [pow_one, div_eq_mul_inv, mul_assoc] using hb
  calc
    _ ≤ |z g - (∫ t in Ioi a, Real.exp (-t) * t ^ (2 * (g : ℝ) - 1 / 2 - 1) * J t) /
        Real.Gamma (2 * (g : ℝ) - 1 / 2)| +
      |(∫ t in Ioi a, Real.exp (-t) * t ^ (2 * (g : ℝ) - 1 / 2 - 1) * J t) /
        Real.Gamma (2 * (g : ℝ) - 1 / 2) - 1| := abs_sub_le _ _ _
    _ ≤ (C₀ * D * Real.exp D) / g + (C₁ + a) / g :=
      add_le_add ((hcircle g (by omega)).trans hc)
        (gamma_mellin_leading_bound J a C₁ ha hC₁ hJ hjump g hg)
    _ = _ := by ring

lemma gamma_contour_leading_transfer (z : ℕ → ℝ) (J : ℝ → ℝ) (a C₀ D C₁ : ℝ)
    (ha : 0 ≤ a) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hC₁ : 0 ≤ C₁)
    (hJ : AEStronglyMeasurable J (volume.restrict (Ioi a)))
    (hjump : ∀ t ∈ Ioi a, |J t - 1| ≤ C₁ / t)
    (hcircle : ∀ g : ℕ, 1 ≤ g →
      |z g - (∫ t in Ioi a, Real.exp (-t) * t ^ (2 * (g : ℝ) - 1 / 2 - 1) * J t) /
        Real.Gamma (2 * (g : ℝ) - 1 / 2)| ≤ C₀ * D ^ g / Real.Gamma (2 * (g : ℝ) - 1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 2 ≤ g → |z g - 1| ≤ C / g := by
  refine ⟨C₀ * D * Real.exp D + C₁ + a + 1, by positivity, ?_⟩
  intro g hg
  exact (gamma_contour_leading_bound z J a C₀ D C₁ ha hC₀ hD hC₁ hJ hjump hcircle g hg).trans
    (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg g))

end WP.Analysis
