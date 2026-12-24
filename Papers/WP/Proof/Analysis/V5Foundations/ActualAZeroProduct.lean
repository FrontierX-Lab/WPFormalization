import Papers.WP.Proof.Analysis.V5Foundations.ActualAZeroCatalog
import Papers.WP.Proof.Analysis.KernelGrowth
import Papers.WP.Proof.External.Hadamard
/-! The actual a zero product uses its proved square-root growth and generic
proved Hadamard factorization. Only standard J0 positive enumeration is deferred. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsAProductProof
open WP.Analysis

theorem a_positive_zero_product_proved :
    (∀ z : ℂ, deriv X z = 0 → z.im = 0 ∧ 0 < z.re) ∧
    (∀ z : ℂ, ‖z‖ < y₀ → deriv X z ≠ 0) ∧
    ∃ roots : ℕ → ℝ, StrictMono roots ∧ (∀ j, 0 < roots j) ∧ roots 0 = y₀ ∧
      (∀ z : ℂ, deriv X z = 0 ↔ ∃ j, z = (roots j : ℂ)) ∧
      (∀ j, iteratedDeriv 2 X (roots j) ≠ 0) ∧
      (∀ z : ℂ, HasProd (fun j => 1-z/(roots j:ℂ)) (deriv X z)) := by
  obtain ⟨ξ,hm,hp,hall⟩ := WP.V5.FoundationsClassical.besselJ0_positive_zero_enumeration
  obtain ⟨η,hηm,hηp,hη0,hηall,hηsimple⟩ := actual_a_catalog_from_j0 ξ hm hp hall
  refine ⟨derivX_zero_real_pos,derivX_ne_zero_of_norm_lt,η,hηm,hηp,hη0,hηall,hηsimple,?_⟩
  have hf : Differentiable ℂ (deriv X) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1
  have hinj : Function.Injective (fun j => (η j:ℂ)) := by
    intro i j hij
    exact hηm.injective (Complex.ofReal_injective hij)
  have hs (j : ℕ) : deriv (deriv X) (η j) ≠ 0 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using hηsimple j
  have hprod := External.hadamard_genus_zero_of_sqrt_growth (deriv X) hf
    (by rw [derivX_zero];exact one_ne_zero) 1 2 (by norm_num) (by norm_num)
    (fun z => by simpa only [one_mul] using derivX_norm_growth z)
    (fun j => (η j:ℂ)) hinj hηall hs
  intro z
  simpa only [derivX_zero,div_one] using hprod z

end WP.V5.FoundationsAProductProof
