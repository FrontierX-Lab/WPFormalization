import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCCriticalFunctions
import Papers.WP.Proof.Analysis.BesselODE
import Papers.WP.Proof.Analysis.ParameterInverse
/-! Literal BC inverse and marked entire functions in the actual X coordinate.
These are scalar functions; no cell/asymptotic/Delta conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis WP.V5.BC Set Filter
open scoped Topology

def scaledInverseMap (y:ℂ) : ℂ := X ((Real.pi:ℂ)^2*y)/(Real.pi:ℂ)^2

def markedEntire (θ:ℝ) (y:ℂ) : ℂ := -y*iteratedDeriv 2 X ((θ:ℂ)^2*y)

lemma scaledInverseMap_hasDerivAt (y:ℂ) :
    HasDerivAt scaledInverseMap (deriv X ((Real.pi:ℂ)^2*y)) y := by
  have hd := ((X_differentiable _).hasDerivAt.comp y
    ((hasDerivAt_id y).const_mul ((Real.pi:ℂ)^2))).div_const ((Real.pi:ℂ)^2)
  simp only [Function.comp_apply,id_eq,mul_one] at hd
  convert hd using 1
  · rfl
  · field_simp

lemma markedEntire_zero_angle (y:ℂ) : markedEntire 0 y=y := by
  have hX2 : iteratedDeriv 2 X (0:ℂ)= -1 := by simpa using iteratedDeriv_X_succ_zero 1
  simp only [markedEntire,Complex.ofReal_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,hX2,mul_neg_one,neg_neg]

lemma markedEntire_pi_eq_inverseMap (y:ℂ) : markedEntire Real.pi y=scaledInverseMap y := by
  have hODE := X_complex_ode ((Real.pi:ℂ)^2*y)
  unfold markedEntire scaledInverseMap
  apply (eq_div_iff (pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero : (Real.pi:ℂ)≠0))).mpr
  linear_combination -hODE

lemma markedEntire_hasDerivAt (θ:ℝ) (y:ℂ) :
    HasDerivAt (markedEntire θ) (deriv X ((θ:ℂ)^2*y)) y := by
  let u := (θ:ℂ)^2*y
  have hD : HasDerivAt (iteratedDeriv 2 X) (iteratedDeriv 3 X u) u := by
    simpa only [←iteratedDeriv_succ] using (iteratedDeriv_X_differentiable 2 u).hasDerivAt
  have hComp := hD.comp y ((hasDerivAt_id y).const_mul ((θ:ℂ)^2))
  have hMul := (hasDerivAt_id y).neg.mul hComp
  simp only [Function.comp_apply,id_eq,Pi.neg_apply,mul_one] at hMul
  convert hMul using 1
  · rfl
  · have hODE := X_complex_ode_iterated 1 u
    simp only [Nat.reduceAdd,Nat.cast_one,one_mul,iteratedDeriv_one] at hODE
    dsimp only [u] at hODE ⊢
    linear_combination hODE

lemma scaledInverseMap_entire : Differentiable ℂ scaledInverseMap :=
  fun y => (scaledInverseMap_hasDerivAt y).differentiableAt

lemma markedEntire_entire (θ:ℝ) : Differentiable ℂ (markedEntire θ) :=
  fun y => (markedEntire_hasDerivAt θ y).differentiableAt

end WP.V5.Brownian.BC.CoefficientRoot
