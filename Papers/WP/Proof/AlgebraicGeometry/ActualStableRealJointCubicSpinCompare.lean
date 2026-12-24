import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentError

/-! Split off any vertical comparison vector without assuming full rank of the WP form. -/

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


theorem bend_covector_add (Q T : Alt d 2) (β : Alt d 1) (ξ η : E →L[ℝ] ℝ)
    {k : ℕ} (hk : k < d) :
    bendCoeff Q T β (ξ + η) k = bendCoeff Q T β ξ k + bendCoeff Q T β η k := by
  simp only [← probe_flux zero_lt_one Q T β _ hk,flux_covector_add,mul_add,
    Finset.sum_add_distrib]

theorem cap_comparison (hd : 1 < d) (Q T : Alt d 2) (β : Alt d 1)
    (ξ : E →L[ℝ] ℝ) (Y : E) (w u v : ℝ) :
    let ζ := ξ + capSlot Q Y
    w * (v * bendCoeff Q T β ξ 0) - v * (w * liouville Q) -
      u * (w * -deriv (fun z : ℝ => liouville (Q + z • T)) 0) -
      2 * (w * (u * bendCoeff Q T β ξ 1)) =
    w * ((β ![Y] - 1) * (v * liouville Q -
      u * deriv (fun z : ℝ => liouville (Q + z • T)) 0) -
      u * flux Q 0 β (capSlot T Y) +
      (v * bendCoeff Q T β ζ 0 - 2 * u * bendCoeff Q T β ζ 1)) := by
  intro ζ
  have h (k : ℕ) (hk : k < d) : bendCoeff Q T β ξ k =
      bendCoeff Q T β (-(capSlot Q Y)) k + bendCoeff Q T β ζ k := by
    rw [← bend_covector_add _ _ _ _ _ hk,show -capSlot Q Y + ζ = ξ by unfold ζ; abel]
  rw [h 0 (lt_trans Nat.zero_lt_one hd),h 1 hd]
  have hQ : ∀ c, Q ![Y, c] = -(-capSlot Q Y) c := by
    intro c
    change Q ![Y, c] = -(-Q ![Y, c])
    rw [neg_neg]
  linear_combination cap_weighted_error Q T β _ Y hQ w u v

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
