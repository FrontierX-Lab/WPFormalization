import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.RootBias

theorem normalized_smul {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (a : ℝ≥0∞) (ha0 : a≠0) (hat : a≠∞) :
    ((a • μ) univ)⁻¹ • (a • μ) = (μ univ)⁻¹ • μ := by
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.mul_inv (Or.inl ha0) (Or.inl hat),smul_smul]
  congr 1
  calc
    (a⁻¹*(μ univ)⁻¹)*a = (μ univ)⁻¹*(a⁻¹*a) := by ac_rfl
    _ = (μ univ)⁻¹ := by rw [ENNReal.inv_mul_cancel ha0 hat,mul_one]

end WP.V5.Brownian.BC.RootBias
