import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneGreen

/-! Harmonic changes of logarithmic frame leave the true Hessian unchanged.
The smooth cutoff instead contributes the oriented divisor form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

def dd (f : ℂ → ℝ) := hessian Radial.J f 1 Complex.I

theorem laplace {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    dd f z = -(4 * π)⁻¹ * (fderiv ℝ (fderiv ℝ f) z 1 1 +
      fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I) := by
  have hs : Radial.J 1 = Complex.I := mul_one _
  have ht : Radial.J Complex.I = -1 := Complex.I_mul_I
  rw [dd, hessian, hs, ht, twice hf, twice hf, map_neg]
  ring

theorem harmonic {f : ℂ → ℝ} {z : ℂ} (hf : ContDiff ℝ ∞ f)
    (hh : HarmonicAt f z) : dd f z = 0 := by
  have he := hh.2.eq_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at he
  rw [laplace hf, he, mul_zero]

theorem sub {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    dd (f - g) z = dd f z - dd g z := by
  have hd (p : ℂ) := fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)
  have he : fderiv ℝ (f - g) = fderiv ℝ f - fderiv ℝ g := funext hd
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.contDiffAt.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ g) z := hg.contDiffAt.fderiv_right (by simp)
  rw [laplace (f := f - g) (hf.sub hg), laplace hf, laplace hg, he,
    fderiv_sub (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))]
  simp only [sub_apply]
  ring

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
