import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual Poincare cotangent energy is preserved by the genuine positive
Möbius action. Only an ordinary derivative of the tested function is assumed;
there is no energy-invariance or star-comparison field. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

def complexGradientDensity (f : ℂ → ℝ) (z : ℍ) : ℝ :=
  z.im ^ 2 * ((fderiv ℝ f (z : ℂ) 1) ^ 2 + (fderiv ℝ f (z : ℂ) Complex.I) ^ 2)

def moebiusComplex (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ :=
  ↑(g • UpperHalfPlane.ofComplex z)

private theorem clm_complex (L : ℂ →L[ℝ] ℝ) (c : ℂ) :
    L c = c.re * L 1 + c.im * L Complex.I := by
  have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    L c = L (c.re • (1 : ℂ) + c.im • Complex.I) := congrArg L hc
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

theorem complex_cotangent_rotation_scale (L : ℂ →L[ℝ] ℝ) (c : ℂ) :
    (L c) ^ 2 + (L (c * Complex.I)) ^ 2 =
      Complex.normSq c * ((L 1) ^ 2 + (L Complex.I) ^ 2) := by
  rw [clm_complex L c, clm_complex L (c * Complex.I)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, add_zero, Complex.normSq_apply]
  ring

theorem complexGradientDensity_moebius (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (z : ℍ) (f : ℂ → ℝ)
    (hf : DifferentiableAt ℝ f ((g • z : ℍ) : ℂ)) :
    complexGradientDensity (f ∘ moebiusComplex g) z =
      complexGradientDensity f (g • z) := by
  let c : ℂ := g.val.det / UpperHalfPlane.denom g z ^ 2
  have hd : HasFDerivAt (moebiusComplex g)
      (c • (1 : ℂ →L[ℝ] ℂ)) (z : ℂ) :=
    (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt.complexToReal_fderiv
  have heq : moebiusComplex g (z : ℂ) = ((g • z : ℍ) : ℂ) := by
    simp [moebiusComplex]
  have hf' : DifferentiableAt ℝ f (moebiusComplex g (z : ℂ)) := by rwa [heq]
  have hc := hf'.hasFDerivAt.comp (z : ℂ) hd
  have h1 : fderiv ℝ (f ∘ moebiusComplex g) (z : ℂ) 1 =
      fderiv ℝ f ((g • z : ℍ) : ℂ) c := by
    rw [hc.fderiv, heq]
    simp
  have hI : fderiv ℝ (f ∘ moebiusComplex g) (z : ℂ) Complex.I =
      fderiv ℝ f ((g • z : ℍ) : ℂ) (c * Complex.I) := by
    rw [hc.fderiv, heq]
    rfl
  have hscale : z.im ^ 2 * Complex.normSq c = (g • z).im ^ 2 := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change z.im ^ 2 * Complex.normSq c =
      (|g.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom g z)) ^ 2
    rw [abs_of_pos hg]
    simp only [c, map_div₀, map_pow, Complex.normSq_ofReal, div_pow]
    ring
  unfold complexGradientDensity
  rw [h1, hI, complex_cotangent_rotation_scale]
  rw [← mul_assoc, hscale]

end WP.V5.Stage1.FermiCollar
