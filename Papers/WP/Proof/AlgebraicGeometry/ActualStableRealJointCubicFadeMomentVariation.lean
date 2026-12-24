import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentSlot

/-! Retain the contraction with the test curvature in the angular first variation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d


theorem cap_shifted (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ)
    (τ : E) (hQ : ∀ v, Q ![τ, v] = -ξ v) (z : ℝ) :
    flux (Q + z • T) 0 β ξ =
      β ![τ] * liouville (Q + z • T) + z * flux (Q + z • T) 0 β (capSlot T τ) := by
  have he : ∀ v, (Q + z • T) ![τ, v] = -(ξ + (-z) • capSlot T τ) v := by
    intro v
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hQ,
      _root_.add_apply, _root_.smul_apply, cap_slot_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  have h := cap_stationary _ β _ τ he
  have hu := boundary_add (Q + z • T) (Q + z • T) β ξ ((-z) • capSlot T τ)
  simp only [boundaryFlux, sub_self, flux_smul] at hu
  rw [hu, neg_mul, ← sub_eq_add_neg] at h
  exact sub_eq_iff_eq_add.mp h

theorem cap_bend_variation (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ)
    (τ : E) (hQ : ∀ v, Q ![τ, v] = -ξ v) :
    2 * bendCoeff Q T β ξ 1 =
      β ![τ] * deriv (fun z : ℝ => liouville (Q + z • T)) 0 +
        flux Q 0 β (capSlot T τ) := by
  obtain ⟨p,_,hp⟩ := volume_polynomial_line Q T
  have hv : DifferentiableAt ℝ (fun z : ℝ => liouville (Q + z • T)) 0 := by
    simp_rw [hp]
    exact (p.hasDerivAt (0 : ℝ)).differentiableAt
  have hf : DifferentiableAt ℝ (fun z : ℝ => flux (Q + z • T) 0 β (capSlot T τ)) 0 := by
    simp_rw [← bendPolynomial_derivative]
    exact (Polynomial.hasDerivAt _ (0 : ℝ)).differentiableAt
  have h := (hv.hasDerivAt.const_mul (β ![τ])).add ((hasDerivAt_id' (0 : ℝ)).mul hf.hasDerivAt)
  rw [bendCoeff_one, bendLinear_deriv]
  simp_rw [cap_shifted Q T β ξ τ hQ]
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have he := h.deriv
  simp only [zero_smul, add_zero, one_mul, zero_mul] at he
  exact he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
