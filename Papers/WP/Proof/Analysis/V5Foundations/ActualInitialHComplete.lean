import Papers.WP.Proof.Analysis.V5Foundations.InitialHRayleighSums
/-! The complete original initial-H statement, using only the actual kernel. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsInitialHProof
open WP.Analysis
theorem initial_h_zero_product_proved :
    (∀ z : ℂ, z ≠ 0 → H 0 z =
      3*(Complex.sin (Complex.sqrt (2*z)) -
        Complex.sqrt (2*z)*Complex.cos (Complex.sqrt (2*z))) /
          (Complex.sqrt (2*z))^3) ∧
    ∃ roots : ℕ → ℝ, StrictMono roots ∧ (∀ j, 0 < roots j) ∧
      (∀ z : ℂ, H 0 z = 0 ↔ ∃ j, z = (roots j : ℂ)) ∧
      (∀ j, deriv (H 0) (roots j) ≠ 0) ∧
      (∀ z : ℂ, HasProd (fun j => 1-z/(roots j : ℂ)) (H 0 z)) ∧
      (∀ m : ℕ, 1 ≤ m →
        HasSum (fun j => (roots j)⁻¹^m) ((m:ℝ)*(logKernelCoeff m 0).re) ∧
        0 < (logKernelCoeff m 0).re) := by
  refine ⟨initial_h_trigonometric_formula,?_⟩
  obtain ⟨ρ,hm,hp,hall,hsimple⟩ := initial_h_ordered_simple_zeros
  obtain ⟨hs,hprod⟩ := initial_h_product_from_catalog ρ hm hp hall hsimple
  have hsR : Summable (fun j => (ρ j)⁻¹) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp _)] using hs
  refine ⟨ρ,hm,hp,hall,hsimple,hprod,?_⟩
  intro m hm1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  exact ⟨initial_h_reciprocal_power_sums ρ hm hp hsR hprod n,logKernelCoeff_zero_succ_pos n⟩

end WP.V5.FoundationsInitialHProof
