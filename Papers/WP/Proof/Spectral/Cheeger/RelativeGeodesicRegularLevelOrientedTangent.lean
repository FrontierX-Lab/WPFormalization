import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Positively oriented tangents to regular real levels in conformal charts. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- The real differential's Euclidean gradient rotated by the positive
complex quarter turn. -/
def orientedLevelTangent (L : ℂ →L[ℝ] ℝ) : ℂ :=
  ⟨-L Complex.I, L 1⟩

/-- A real-linear differential evaluates in the coordinate basis. -/
lemma realDifferential_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L h.symm
    _ = z.re * L 1 + z.im * L Complex.I := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The oriented tangent belongs to the original real differential's kernel. -/
theorem orientedLevelTangent_tangent (L : ℂ →L[ℝ] ℝ) : L (orientedLevelTangent L) = 0 := by
  rw [realDifferential_apply]
  change -L Complex.I * L 1 + L 1 * L Complex.I = 0
  ring

/-- Nonzero real differentials have a nonzero oriented tangent. -/
theorem orientedLevelTangent_ne_zero {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) :
    orientedLevelTangent L ≠ 0 := by
  intro h
  have h₁ := congrArg Complex.im h
  have h₂ := congrArg Complex.re h
  change L 1 = 0 at h₁
  change -L Complex.I = 0 at h₂
  apply hL
  ext z
  rw [realDifferential_apply, h₁, neg_eq_zero.mp h₂]
  simp

/-- An invertible holomorphic transition transports the tangent in the
positive direction, with factor equal to the squared modulus of its derivative. -/
theorem orientedLevelTangent_conformal_change (D : ℂ →L[ℂ] ℂ) (L : ℂ →L[ℝ] ℝ) :
    D (orientedLevelTangent (L.comp (D.restrictScalars ℝ))) =
      Complex.normSq (D 1) • orientedLevelTangent L := by
  let a := D 1
  have hD (z : ℂ) : D z = z * a := by
    change D z = z • D 1
    rw [← D.map_smul]
    simp
  have hI : D Complex.I = Complex.I * a := hD _
  rw [hD]
  apply Complex.ext
  · simp only [orientedLevelTangent, ContinuousLinearMap.comp_apply,
      Complex.mul_re, Complex.smul_re,
      Complex.normSq_apply]
    change -L (D Complex.I) * a.re - L (D 1) * a.im =
      (a.re * a.re + a.im * a.im) * -L Complex.I
    rw [hI, realDifferential_apply L (Complex.I * a), show D 1 = a from rfl,
      realDifferential_apply L a]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, zero_add]
    ring
  · simp only [orientedLevelTangent, ContinuousLinearMap.comp_apply,
      Complex.mul_im, Complex.smul_im,
      Complex.normSq_apply]
    change -L (D Complex.I) * a.im + L (D 1) * a.re =
      (a.re * a.re + a.im * a.im) * L 1
    rw [hI, realDifferential_apply L (Complex.I * a), show D 1 = a from rfl,
      realDifferential_apply L a]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, zero_add]
    ring

end WP.Spectral.RelativeGeodesic
