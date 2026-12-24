module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

noncomputable section

namespace DiskAlternatingArea

/-- The determinant of the genuine oriented real basis `1,I` is the planar determinant. -/
theorem basisOneI_det (u v : ℂ) :
    Complex.basisOneI.det ![u, v] = u.re * v.im - u.im * v.re := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
  ring

/-- Evaluation of an actual complex-valued real alternating two-form in arbitrary directions. -/
theorem twoForm_apply_eq_det_smul (w : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (u v : ℂ) :
    w ![u, v] = (u.re * v.im - u.im * v.re) • w ![1, Complex.I] := by
  apply Complex.ext
  · have h := congrArg (fun a : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ => a ![u, v])
      ((Complex.reLm.compAlternatingMap w.toAlternatingMap).eq_smul_basis_det
        Complex.basisOneI)
    simpa [Complex.coe_basisOneI, basisOneI_det, mul_comm] using h
  · have h := congrArg (fun a : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ => a ![u, v])
      ((Complex.imLm.compAlternatingMap w.toAlternatingMap).eq_smul_basis_det
        Complex.basisOneI)
    simpa [Complex.coe_basisOneI, basisOneI_det, mul_comm] using h

/-- Polar radial and angular tangent vectors have oriented area equal to the radius. -/
theorem twoForm_polar_tangents (w : ℂ [⋀^Fin 2]→L[ℝ] ℂ) (r θ : ℝ) :
    w ![(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I,
      (-(r * Real.sin θ) : ℝ) + (r * Real.cos θ : ℝ) * Complex.I] =
      r • w ![1, Complex.I] := by
  rw [twoForm_apply_eq_det_smul]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [congrArg (r * ·) (Real.sin_sq_add_cos_sq θ)]

end DiskAlternatingArea
