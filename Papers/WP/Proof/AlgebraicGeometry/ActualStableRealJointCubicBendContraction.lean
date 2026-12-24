import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendLinear
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentAlong

/-! The moment covector contracts angular flux to the Liouville polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ContinuousAlternatingMap
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Polynomial
variable {d : ℕ}
local notation "E" => RealModel d

theorem stationary_contraction (Q : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ)
    {τ : E} (hθ : θ ![τ] = 1) (hQ : ∀ v, Q ![τ, v] = -ξ v) :
    flux Q 0 θ ξ = liouville Q := by
  have he := twist_density τ Q θ ξ hθ hQ 1
  rw [one_smul] at he
  rw [← along_angle Q 0 θ ξ ξ, add_zero, ← localized_flux, radial_endpoint, he]
  ring

theorem bendPolynomial_derivative (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (a : ℝ) :
    (Polynomial.X * bendPolynomial Q T θ ξ).derivative.eval a =
      flux (Q + a • T) 0 θ ξ := by
  have he : (fun x => (Polynomial.X * bendPolynomial Q T θ ξ).eval x) =
      fun x => ∫ y in (0 : ℝ)..x, directionalVolume Q T θ ξ y := by
    funext x
    rw [eval_mul, eval_X, bendPolynomial_eval, ← flux_angle_smul]
    simpa only [zero_smul, add_zero, zero_add] using segment_flux Q T θ ξ 0 x
  have hc := direction_continuous Q T θ ξ
  have h := (Polynomial.X * bendPolynomial Q T θ ξ).hasDerivAt a
  rw [he] at h
  rw [singleton_flux]
  exact h.unique (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt)

theorem bendLinear_deriv (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    bendLinear Q θ ξ T = deriv (fun z : ℝ => flux (Q + z • T) 0 θ ξ) 0 / 2 := by
  rw [← bendCoeff_one, bendCoeff]
  simp_rw [← bendPolynomial_derivative]
  let p : Polynomial ℝ := Polynomial.X * bendPolynomial Q T θ ξ
  have h := (p.derivative.hasDerivAt (0 : ℝ)).deriv
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative] at h
  unfold p at h
  rw [coeff_X_mul] at h
  rw [h]
  push_cast
  ring

theorem bendLinear_contraction (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ)
    {τ : E} (hθ : θ ![τ] = 1) (hQ : ∀ v, Q ![τ, v] = -ξ v)
    (hT : ∀ v, T ![τ, v] = 0) :
    bendLinear Q θ ξ T = deriv (fun z : ℝ => liouville (Q + z • T)) 0 / 2 := by
  have h (z : ℝ) : flux (Q + z • T) 0 θ ξ = liouville (Q + z • T) := by
    apply stationary_contraction _ _ _ hθ
    intro v
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hT,
      smul_zero, add_zero, hQ]
  rw [bendLinear_deriv]
  simp_rw [h]

theorem bendLinear_contraction_smul (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ)
    {τ : E} (hθ : θ ![τ] = 1) (hQ : ∀ v, Q ![τ, v] = -ξ v)
    (hT : ∀ v, T ![τ, v] = 0) (r : ℝ) :
    bendLinear Q θ (r • ξ) T = r * (deriv (fun z : ℝ => liouville (Q + z • T)) 0 / 2) := by
  rw [← bendLinear_contraction _ _ _ _ hθ hQ hT, bendLinear_deriv, bendLinear_deriv]
  simp_rw [flux_smul]
  rw [deriv_const_mul_field, mul_div_assoc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
