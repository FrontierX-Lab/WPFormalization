import Papers.WP.Proof.Spectral.RawLowSpace.Mass
import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexStarLowCount

/-! The upper min–max implication of (Q.14) on the original low space. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.PruningRetainedStarUpper

open MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Spectral.RawLowSpace
open WP.V5.Spectral WP.V5.Spectral.SupercriticalStar WP.V5.Spectral.ComplexStar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
  (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- The mass and energy comparisons (Q.11), (Q.13) on the full original
window imply its positive counting bound, with exactly one zero removed. -/
theorem actual_low_count_le_star_of_comparison {r : ℕ} (m₀ : ℝ) (m κ : Fin r → ℝ)
    (hm₀ : 0 < m₀) (hm : ∀ i, 0 < m i) (hκ : ∀ i, 0 < κ i)
    (Λ a B : ℝ) (hΛ : 0 ≤ Λ) (ha : 0 < a) (hB : 0 ≤ B)
    (J : rawWindow Γ hG Λ →ₗ[ℂ] (Option (Fin r) → ℂ))
    (hmass : ∀ f, a * ‖((rawToWindow Γ hG Λ f) : ActualPDE.L2Space Γ)‖ ^ 2 ≤
      complexStarMass m₀ m (J f))
    (henergy : ∀ f, complexStarEnergy κ (J f) ≤
      B * (WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
        (rawToWindow Γ hG Λ f : ActualPDE.L2Space Γ)).toReal) :
    ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ Λ} ≤
      (starPositiveCount m₀ m κ (B * Λ / a) : ℝ≥0∞) := by
  have hinj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hh := hmass f
    have hzero : complexStarMass m₀ m (0 : Option (Fin r) → ℂ) = 0 := by
      simp [complexStarMass]
    rw [hf, hzero] at hh
    have ht : ‖((rawToWindow Γ hG Λ f) : ActualPDE.L2Space Γ)‖ = 0 := by
      by_contra hn
      exact (not_lt_of_ge hh) (mul_pos ha (sq_pos_of_ne_zero hn))
    have hv : rawToWindow Γ hG Λ f = 0 := Subtype.ext (norm_eq_zero.mp ht)
    exact (rawToWindow_bijective Γ hG Λ).1 (hv.trans (map_zero _).symm)
  have hrayleigh (f : rawWindow Γ hG Λ) :
      (WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
        (rawToWindow Γ hG Λ f : ActualPDE.L2Space Γ)).toReal ≤
          Λ * ‖((rawToWindow Γ hG Λ f) : ActualPDE.L2Space Γ)‖ ^ 2 := by
    have hfinite : ENNReal.ofReal Λ *
        ENNReal.ofReal (‖((rawToWindow Γ hG Λ f) : ActualPDE.L2Space Γ)‖ ^ 2) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hraw := ENNReal.toReal_mono hfinite (windowPlusConstant_rayleigh Γ hG Λ hΛ _ (rawToWindow Γ hG Λ f).property)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ,
      ENNReal.toReal_ofReal (sq_nonneg _)] using hraw
  have hsub (v : Option (Fin r) → ℂ) (hv : v ∈ LinearMap.range J) :
      complexStarEnergy κ v ≤ (B * Λ / a) * complexStarMass m₀ m v := by
    obtain ⟨f, rfl⟩ := hv
    calc
      _ ≤ B * (WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG
          (rawToWindow Γ hG Λ f : ActualPDE.L2Space Γ)).toReal := henergy f
      _ ≤ B * (Λ * ‖((rawToWindow Γ hG Λ f) : ActualPDE.L2Space Γ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hrayleigh f) hB
      _ = (B * Λ / a) * (a * ‖((rawToWindow Γ hG Λ f) : ActualPDE.L2Space Γ)‖ ^ 2) := by
        field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmass f)
        (div_nonneg (mul_nonneg hB hΛ) ha.le)
  have hd := complex_star_low_subspace_dimension m₀ m κ hm₀ hm (B * Λ / a)
    (LinearMap.range J) hsub
  rw [LinearMap.finrank_range_of_inj hinj] at hd
  have hcount : Module.finrank ℂ (rawWindow Γ hG Λ) - 1 ≤
      starLowCount m₀ m κ (B * Λ / a) := by omega
  rw [starPositiveCount_eq_low m₀ m κ hm₀ hm hκ,
    ← rawWindow_dimension_minus_one_eq_original_count Γ hG Λ]
  exact_mod_cast hcount

end WP.V5.Stage1.PruningRetainedStarUpper
