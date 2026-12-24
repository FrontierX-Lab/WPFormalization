import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.CutoffGraphEnergy

/-! Exact compact-cutoff Rayleigh identity on the original complete quotient. -/

noncomputable section

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff ComplexConjugate

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Multiplying an actual eigenfunction by a real smooth compact cutoff
adds exactly the weighted cutoff-gradient energy to its eigenvalue term. -/
theorem actual_eigenfunction_compact_cutoff_rayleigh
    (lam : ℝ) (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ lam u)
    (χ : ActualPDE.Surface Γ → ℝ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ fun p => (χ p : ℂ))
      ActualPDE.upperHalfPlaneSet)
    (hχK : HasCompactSupport χ) :
    let f (p : ActualPDE.Surface Γ) : ℂ := (χ p : ℂ) * u p
    let hF : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) ActualPDE.upperHalfPlaneSet :=
      (by
        have h := (ActualOperator.actual_smooth_cutoff_mul Γ u hu.1 χ hχ hχK 1 one_ne_zero).1.1
        simpa only [pow_one] using (h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)))
    let hC : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ fun p => (χ p : ℂ))
        ActualPDE.upperHalfPlaneSet := hχ.of_le (by simp)
    (∫ p, complexSurfaceGradientDensity Γ f hF p ∂ActualPDE.surfaceArea Γ) =
      lam * (∫ p, ‖f p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) +
      ∫ p, complexSurfaceGradientDensity Γ (fun p => (χ p : ℂ)) hC p *
        ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  intro f hF hC
  let v : ActualPDE.Surface Γ → ℂ := fun p => (lam : ℂ) * u p
  have hv : MemLp v 2 (ActualPDE.surfaceArea Γ) := hu.1.2.const_smul (lam : ℂ)
  have h := ActualOperator.actual_smooth_cutoff_graph_energy Γ u v hu.1 hv hu.2 χ hχ hχK
  change (∫ p, complexSurfaceGradientDensity Γ f hF p ∂ActualPDE.surfaceArea Γ) =
    (∫ p, (χ p : ℂ) ^ 2 * (conj (u p) * v p) ∂ActualPDE.surfaceArea Γ).re +
      ∫ p, complexSurfaceGradientDensity Γ (fun p => (χ p : ℂ)) hC p *
        ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ at h
  have hPoint (p : ActualPDE.Surface Γ) :
      (χ p : ℂ) ^ 2 * (conj (u p) * v p) = ((lam * ‖f p‖ ^ 2 : ℝ) : ℂ) := by
    change (χ p : ℂ) ^ 2 * (conj (u p) * ((lam : ℂ) * u p)) =
      ((lam * ‖(χ p : ℂ) * u p‖ ^ 2 : ℝ) : ℂ)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
    rw [mul_left_comm (conj (u p)), Complex.conj_mul']
    ring
  simp_rw [hPoint] at h
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul] at h
  exact h

end WP.V5.Spectral.Classical
