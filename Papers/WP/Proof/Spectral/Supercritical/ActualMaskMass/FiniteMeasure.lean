import Papers.WP.Proof.Spectral.Supercritical.ActualCoreVariance.MeanSquare

/-! Nonnegative integral form of the exact finite complex mean-square identity. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Stage1.ActualMaskMass
open WP.V5.Stage1.ActualCoreVariance

theorem complex_mean_square_decomposition_nn {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (u : X→ℂ) (hu : MemLp u 2 mu) :
    (∫⁻x,ENNReal.ofReal (‖u x‖^2)∂mu)=
      ENNReal.ofReal (mu.real univ*‖(⨍y,u y∂mu)‖^2)+
        ∫⁻x,ENNReal.ofReal (‖u x-(⨍y,u y∂mu)‖^2)∂mu := by
  have hc : Integrable (fun x=>‖u x-(⨍y,u y∂mu)‖^2) mu :=
    (hu.sub (memLp_const _)).norm.integrable_sq
  rw [←ofReal_integral_eq_lintegral_ofReal hu.norm.integrable_sq
      (Filter.Eventually.of_forall fun _=>sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal hc (Filter.Eventually.of_forall fun _=>sq_nonneg _),
    complex_mean_square_decomposition mu u hu]
  exact ENNReal.ofReal_add (mul_nonneg measureReal_nonneg (sq_nonneg _))
    (integral_nonneg fun _=>sq_nonneg _)

end WP.V5.Stage1.ActualMaskMass
