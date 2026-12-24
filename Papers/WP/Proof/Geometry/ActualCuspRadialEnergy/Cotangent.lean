import Papers.WP.Proof.Geometry.ActualCuspRadialEnergy.Derivative

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups

/-- Complex-valued cotangent rotation, with coefficient ONE for each real
component. This is an algebraic adapter to the existing gradient owner. -/
lemma complex_cotangent_norm_rotation (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    ‖L c‖^2 + ‖L (c*Complex.I)‖^2 =
      Complex.normSq c * (‖L 1‖^2 + ‖L Complex.I‖^2) := by
  have hr := complex_cotangent_rotation_scale (Complex.reCLM.comp L) c
  have hi := complex_cotangent_rotation_scale (Complex.imCLM.comp L) c
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hr hi
  simp only [Complex.sq_norm, Complex.normSq_apply] at *
  linear_combination hr + hi

/-- The actual complex Fréchet gradient in an SL frame, without introducing
a second quotient density or an energy-invariance premise. -/
theorem frame_derivative_energy (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det)
    (z : ℍ) (f : ℂ → ℂ) (hf : DifferentiableAt ℝ f ((g • z : ℍ) : ℂ)) :
    z.im^2 * (‖fderiv ℝ (f ∘ moebiusComplex g) (z:ℂ) 1‖^2 +
      ‖fderiv ℝ (f ∘ moebiusComplex g) (z:ℂ) Complex.I‖^2) =
    (g • z).im^2 * (‖fderiv ℝ f ((g • z:ℍ):ℂ) 1‖^2 +
      ‖fderiv ℝ f ((g • z:ℍ):ℂ) Complex.I‖^2) := by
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
  rw [h1,hI,complex_cotangent_norm_rotation,←mul_assoc,hscale]

end WP.V5.Spectral.CuspRadialEnergy
