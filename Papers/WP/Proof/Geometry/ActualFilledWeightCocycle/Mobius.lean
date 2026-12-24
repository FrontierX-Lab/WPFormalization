import Papers.WP.Proof.Geometry.HyperbolicSmooth

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane MatrixGroups

/-- The actual holomorphic SL action in the original complex H2 chart. -/
def mobiusComplex (P : SL(2,ℝ)) (z : ℂ) : ℂ := ((P • UpperHalfPlane.ofComplex z : ℍ) : ℂ)

/-- Exact hyperbolic metric coefficient transition. The derivative and
imaginary-part laws are the already formalized ACTUAL Moebius formulas. -/
theorem mobius_hyperbolic_weight (P : SL(2,ℝ)) (z : ℍ) :
    1/z.im^2 = (1/(P • z).im^2)*‖deriv (mobiusComplex P) (z:ℂ)‖^2 := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P
  have hg : 0 < g.val.det := by simp [g]
  have hd := UpperHalfPlane.deriv_smul hg z
  have hi := UpperHalfPlane.im_smul_eq_div_normSq g z
  change deriv (mobiusComplex P) (z:ℂ) = _ at hd
  have hdet : g.val.det = 1 := by simp [g]
  have hdet' : g.det.val = 1 := by simp [g]
  rw [hdet] at hd
  rw [hdet'] at hi
  have hden : UpperHalfPlane.denom g z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  change 1/z.im^2 = (1/(g • z).im^2)*‖deriv (mobiusComplex P) (z:ℂ)‖^2
  rw [hd,hi]
  simp only [Complex.ofReal_one,abs_one,one_mul,one_div,norm_inv,norm_pow,Complex.normSq_eq_norm_sq]
  field_simp [(norm_ne_zero_iff.mpr hden),z.im_ne_zero]
end WP.V5.Spectral.FilledWeightCocycle
