import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakInterpolate

/-! Stokes comparison for successive changes of primitive on an open set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {I J : Type} {N : ℕ}

theorem flipped_flux (Q A : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    boundaryFlux (Q + A) Q η ξ = flux Q A η ξ := by
  have hf := segment_flux Q A η ξ 1 (-1)
  have hg := segment_flux Q A η ξ 0 1
  rw [one_smul, neg_one_smul, neg_one_smul, add_neg_cancel, intervalIntegral.integral_symm] at hf
  rw [zero_smul, add_zero, one_smul, one_smul, zero_add] at hg
  have hn := flux_angle_smul (Q + A) (-A) η ξ (-1)
  rw [neg_one_smul, neg_one_mul] at hn
  rw [hn, ← hg] at hf
  rw [boundaryFlux, show Q - (Q + A) = -A by abel]
  exact neg_inj.mp hf

theorem flux_interpolation (Q A : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) (t : ℝ) :
    flux Q (t • A) (t • η) ξ =
      ∑ r : Fin (d + 1), slot r t * flux Q (node r • A) (node r • η) ξ := by
  have hd : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      ∀ c : ℝ, flux Q (c • A) (c • η) ξ = p.eval c := by
    cases d with
    | zero => exact ⟨0, by simp, fun _ => (Polynomial.eval_zero).symm⟩
    | succ j =>
      let V := RealModel (j + 1)
      let R := Alt (j + 1) (2 * j + 1)
      let Y := ContinuousLinearMap.smulRightL ℝ V R ξ
      let L := alternatizeUncurryFinCLM (n := 2 * j + 1) ℝ V ℝ
      let e := Pi.basisFun ℝ (Fin (2 * j + 1 + 1))
      let w := ContinuousAlternatingMap.apply ℝ V ℝ e
      obtain ⟨p, hp, h⟩ := transgress_polynomial Q A Q η j
        ((((j + 1).factorial : ℝ)⁻¹) • (w.comp (L.comp Y)))
      refine ⟨Polynomial.X * p, ?_, fun t => ?_⟩
      · exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
      rw [Polynomial.eval_mul, Polynomial.eval_X, ← h, flux_angle_smul, ← flipped_flux,
        boundaryFlux, flux_succ, _root_.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rfl
  exact interpolate hd t

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
