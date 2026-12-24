import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerProduct

/-! Contraction of the moment correction along the physical twist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory ContinuousAlternatingMap
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Polynomial
variable {d : ℕ}
local notation "E" => RealModel d

private theorem moment_exchange (P : Alt d 2) (m : E → ℝ) (x : E) (ξ : E →L[ℝ] ℝ) :
    flux P 0 (df m x) ξ =
      -flux P 0 (ofSubsingleton ℝ E ℝ (0 : Fin 1) ξ) (fderiv ℝ m x) := by
  let η := ofSubsingleton ℝ E ℝ (0 : Fin 1) ξ
  let μ := fderiv ℝ m x
  have he : realModelOneWedge ξ (df m x) = realModelOneWedge ((-1 : ℝ) • μ) η := by
    apply bilinear_injective
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    change realModelOneWedge ξ (df m x) ![u, v] = realModelOneWedge ((-1 : ℝ) • μ) η ![u, v]
    rw [realModelOneWedge_apply, realModelOneWedge_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
    have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
    have ha (w : E) : df m x ![w] = μ w := rfl
    have hb (w : E) : η ![w] = ξ w := rfl
    simp [h₀,h₁,ha,hb]
    ring
  rw [← localized_flux, he, localized_flux, flux_smul, neg_one_mul]

theorem bendCoeff_moment (Q T : Alt d 2) (θ : Alt d 1) (m : E → ℝ) (x : E)
    (ξ : E →L[ℝ] ℝ) {τ : E} (hθ : θ ![τ] = 1)
    (hQ : ∀ v, Q ![τ, v] = -fderiv ℝ m x v) (hT : ∀ v, T ![τ, v] = 0) (j : ℕ) :
    bendCoeff Q T (df m x) ξ j = -ξ τ * bendCoeff Q T θ (fderiv ℝ m x) j := by
  have hz : fderiv ℝ m x τ = 0 := by
    have h := swap_pair Q τ τ
    rw [hQ] at h
    linarith
  rw [bendCoeff_stationary, bendCoeff_stationary, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv (v : E) (h : fderiv ℝ m x v = 0) : (Q + node i • T) ![τ, v] = 0 := by
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hT, smul_zero,
      add_zero, hQ, h, neg_zero]
  rw [moment_exchange, flux_angular _ _ _ θ _ τ hθ hz hv (by simpa only [add_zero] using hv)]
  rw [show ofSubsingleton ℝ E ℝ (0 : Fin 1) ξ ![τ] = ξ τ from rfl]
  ring

theorem shiftSlope_moment (Q T : Alt d 2) (θ : Alt d 1) (m : E → ℝ) (x : E)
    (ξ : E →L[ℝ] ℝ) {τ : E} (hθ : θ ![τ] = 1)
    (hQ : ∀ v, Q ![τ, v] = -fderiv ℝ m x v) (hT : ∀ v, T ![τ, v] = 0) :
    shiftSlope Q T (df m x) ξ (m x) =
      -ξ τ * shiftSlope Q T θ (fderiv ℝ m x) (m x) := by
  rw [shiftSlope, shiftSlope, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bendCoeff_moment Q T θ m x ξ hθ hQ hT, mul_left_comm]

theorem shiftSlope_derivative (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (m : ℝ) :
    shiftSlope Q T θ ξ m = deriv (fun z : ℝ => bendLinear (Q + z • T) θ ξ T) (-m) := by
  let f (j : ℕ) (z : ℝ) := shiftFactor j * z ^ (j - 1) * bendCoeff Q T θ ξ j
  have h (j : ℕ) (_ : j ∈ Finset.range d) :
      HasDerivAt (f j)
        (shiftFactor j * ((j - 1 : ℕ) : ℝ) * (-m) ^ (j - 2) * bendCoeff Q T θ ξ j) (-m) := by
    have he := ((hasDerivAt_pow (j - 1) (-m)).const_mul (shiftFactor j)).mul_const
      (bendCoeff Q T θ ξ j)
    simpa only [Nat.sub_sub, ← mul_assoc, f] using he
  have he (z : ℝ) : bendLinear (Q + z • T) θ ξ T = ∑ j ∈ Finset.range d, f j z := by
    rw [← bendCoeff_one, bendCoeff_shift_one]
    rfl
  rw [funext he]
  exact (HasDerivAt.fun_sum h).deriv.symm

theorem shiftSlope_contraction (Q T : Alt d 2) (θ : Alt d 1) (m : E → ℝ) (x : E)
    (ξ : E →L[ℝ] ℝ) {τ : E} (hθ : θ ![τ] = 1)
    (hQ : ∀ v, Q ![τ, v] = -fderiv ℝ m x v) (hT : ∀ v, T ![τ, v] = 0) :
    shiftSlope Q T (df m x) ξ (m x) =
      -ξ τ * (deriv (deriv (fun z : ℝ => liouville (Q + z • T))) (-m x) / 2) := by
  let f := fun z : ℝ => liouville (Q + z • T)
  have he (z : ℝ) : bendLinear (Q + z • T) θ (fderiv ℝ m x) T = deriv f z / 2 := by
    have hz (v : E) : (Q + z • T) ![τ, v] = -fderiv ℝ m x v := by
      rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hT, smul_zero,
        add_zero, hQ]
    have hf (w : ℝ) : liouville (Q + z • T + w • T) = f (z + w) := by
      rw [add_assoc, ← add_smul]
    rw [bendLinear_contraction _ _ _ _ hθ hz hT, funext hf, deriv_comp_const_add, add_zero]
  rw [shiftSlope_moment Q T θ m x ξ hθ hQ hT, shiftSlope_derivative, funext he, deriv_div_const]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
