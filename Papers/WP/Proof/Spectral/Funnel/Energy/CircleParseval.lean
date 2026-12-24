import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.ActualCircleCoefficients
import Mathlib.Analysis.Fourier.AddCircle

/-! Full Parseval for the same period-one coefficients used in (K.13). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.FermiCollar

open Set MeasureTheory
open scoped ComplexConjugate

/-- The interval Fourier coefficient in Mathlib is precisely the original
coefficient at period one, with the same signs and normalization. -/
theorem period_one_fourierCoeff_eq (f : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f m = actualCircleCoefficient f m := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, actualCircleCoefficient, circleMode_conj]
  congr 1
  funext x
  rw [fourier_coe_apply, sub_zero, Complex.ofReal_one, div_one, smul_eq_mul]
  congr 1
  unfold circleMode
  congr 1
  push_cast
  ring

/-- Complete two-sided integer Parseval on the physical period-one
coefficient, with no norm-difference, missing zero mode or ambient factor. -/
theorem actualCircleCoefficients_parseval (f : ℝ → ℂ) (hf : Continuous f) :
    HasSum (fun m : ℤ => ‖actualCircleCoefficient f m‖ ^ 2)
      (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) := by
  have hL2 : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      ((hf.norm.pow 2).intervalIntegrable 0 1).1
  simpa only [period_one_fourierCoeff_eq, sub_zero, inv_one, one_smul] using
    hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hL2

end WP.V5.Stage1.FermiCollar
