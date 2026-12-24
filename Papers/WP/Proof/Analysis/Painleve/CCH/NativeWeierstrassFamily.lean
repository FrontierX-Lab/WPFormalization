import Papers.WP.Proof.Analysis.Painleve.CCH.NativeACQEnergy
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

/-! The actual Weierstrass family of the original cubic r²=u³/3+u²+s.
The vertical coordinate is exactly sqrt(3)*r. Discriminant conventions
are those of Mathlib, computed directly from all five coefficients. -/
noncomputable section
namespace WP.Analysis.PainleveNativeElliptic
open Complex

def nativeCubic (u s : ℂ) : ℂ := u ^ 3 / 3 + u ^ 2 + s

def nativeWeierstrass (s : ℂ) : WeierstrassCurve ℂ := ⟨0,3,0,0,3 * s⟩

lemma native_vertical_scale_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

lemma native_vertical_scale_ne_zero : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

/-- Exact equivalence with the original cubic, with no abstract model replacement. -/
theorem nativeWeierstrass_equation_iff (u r s : ℂ) :
    (nativeWeierstrass s).toAffine.Equation u (((Real.sqrt 3 : ℝ) : ℂ) * r) ↔
      r ^ 2 = nativeCubic u s := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [nativeWeierstrass, zero_mul, add_zero, mul_pow,
    native_vertical_scale_sq]
  constructor
  · intro h
    unfold nativeCubic
    linear_combination h / 3
  · intro h
    unfold nativeCubic at h
    linear_combination 3 * h

theorem nativeWeierstrass_discriminant (s : ℂ) :
    (nativeWeierstrass s).Δ = -1296 * s * (3 * s + 4) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, nativeWeierstrass]
  ring

lemma nativeWeierstrass_c4 (s : ℂ) : (nativeWeierstrass s).c₄ = 144 := by
  norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    nativeWeierstrass]

lemma nativeWeierstrass_c6 (s : ℂ) : (nativeWeierstrass s).c₆ = -1728 - 2592 * s := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, nativeWeierstrass]
  ring

theorem nativeWeierstrass_discriminant_ne_zero_iff (s : ℂ) :
    (nativeWeierstrass s).Δ ≠ 0 ↔ s ≠ 0 ∧ s ≠ -4 / 3 := by
  have hf : 3 * s + 4 = 0 ↔ s = -4 / 3 := by
    constructor
    · intro h
      linear_combination h / 3
    · intro h
      linear_combination 3 * h
  rw [nativeWeierstrass_discriminant]
  simp only [mul_ne_zero_iff, ne_eq, hf]
  norm_num

/-- Precisely the two bad parameters of the actual family. -/
theorem nativeWeierstrass_elliptic_iff (s : ℂ) :
    (nativeWeierstrass s).IsElliptic ↔ s ≠ 0 ∧ s ≠ -4 / 3 := by
  constructor
  · intro h
    exact (nativeWeierstrass_discriminant_ne_zero_iff s).mp h.isUnit.ne_zero
  · intro h
    exact ⟨isUnit_iff_ne_zero.mpr ((nativeWeierstrass_discriminant_ne_zero_iff s).mpr h)⟩

lemma nativeWeierstrass_singular_zero :
    (nativeWeierstrass 0).toAffine.Equation 0 0 ∧
      ¬(nativeWeierstrass 0).toAffine.Nonsingular 0 0 := by
  norm_num [WeierstrassCurve.Affine.equation_iff,
    WeierstrassCurve.Affine.nonsingular_iff', nativeWeierstrass]

lemma nativeWeierstrass_singular_minus_four_thirds :
    (nativeWeierstrass (-4 / 3)).toAffine.Equation (-2) 0 ∧
      ¬(nativeWeierstrass (-4 / 3)).toAffine.Nonsingular (-2) 0 := by
  norm_num [WeierstrassCurve.Affine.equation_iff,
    WeierstrassCurve.Affine.nonsingular_iff', nativeWeierstrass]

end WP.Analysis.PainleveNativeElliptic
