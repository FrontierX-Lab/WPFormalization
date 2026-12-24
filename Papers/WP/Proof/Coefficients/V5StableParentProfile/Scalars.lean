import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GroupWithZero.Units.Basic

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.StableParentProfile

lemma inverse_nat_power_ratio (u : ℝ) (hu : u ≠ 0) (g N : ℕ) :
    (u⁻¹)^N / (u⁻¹)^g = u^((g : ℤ)-(N : ℤ)) := by
  rw [zpow_sub₀ hu,zpow_natCast,zpow_natCast,inv_pow,inv_pow]
  field_simp

/-- All source action exponents stay signed integers. No natural subtraction
is introduced when the numerator complexity exceeds the parent complexity. -/
lemma physical_factor_ratio (u v ρ γ : ℝ) (hu : 0 < u) (hv : 0 < v) (hρ : 0 < ρ)
    (hγ : γ ≠ 0) (g N h H : ℕ) (a b : ℝ) :
    ((u⁻¹)^N * (v⁻¹)^H * Real.rpow ρ a) /
        ((u⁻¹)^g * (v⁻¹)^h * Real.rpow ρ b * γ) =
      u^((g : ℤ)-(N : ℤ)) * v^((h : ℤ)-(H : ℤ)) * Real.rpow ρ (a-b) / γ := by
  have hup : (u⁻¹)^g ≠ 0 := pow_ne_zero _ (inv_ne_zero hu.ne')
  have hvp : (v⁻¹)^h ≠ 0 := pow_ne_zero _ (inv_ne_zero hv.ne')
  have hρp : Real.rpow ρ b ≠ 0 := (Real.rpow_pos_of_pos hρ b).ne'
  calc
    _ = ((u⁻¹)^N / (u⁻¹)^g) * ((v⁻¹)^H / (v⁻¹)^h) *
        (Real.rpow ρ a / Real.rpow ρ b) / γ := by field_simp
    _ = _ := by
      rw [inverse_nat_power_ratio u hu.ne',inverse_nat_power_ratio v hv.ne']
      simp only [Real.rpow_eq_pow]
      rw [Real.rpow_sub hρ]

end WP.V5.Stage1.StableParentProfile
