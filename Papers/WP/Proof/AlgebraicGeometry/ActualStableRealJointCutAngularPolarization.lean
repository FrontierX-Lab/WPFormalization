import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularWedge

/-! Localize a single curvature factor in a mixed volume by finite interpolation. -/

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


theorem localized_succ (Q A T : Alt (d + 1) 2) :
    localizedMass Q A T =
      crossed Q (Q + A) T d (Pi.basisFun ℝ (Fin (2 * (d + 1)))) / (d + 1).factorial := by
  let V := RealModel (d + 1)
  let e := Pi.basisFun ℝ (Fin (2 * (d + 1)))
  let L := (((d + 1).factorial : ℝ)⁻¹) • ContinuousAlternatingMap.apply ℝ V ℝ e
  let G (t : ℝ) := t • crossed Q (Q + t • A) T d
  have h (t : ℝ) : HasDerivAt (L ∘ G)
      (deriv (fun y : ℝ => liouville (Q + t • A + y • T)) 0) t := by
    have hs := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (power_slope (Q + t • A) T 0 d)
    have he : (fun y : ℝ => liouville (Q + t • A + y • T)) =
        L ∘ (fun y : ℝ => power (Q + t • A + y • T) (d + 1)) := by
      funext y
      rw [liouville,Function.comp_apply,div_eq_inv_mul]
      rfl
    rw [he,hs.deriv,zero_smul,add_zero]
    exact L.hasFDerivAt.comp_hasDerivAt t (segment_slope Q A T t d)
  have hc : Continuous (fun t : ℝ => deriv (fun y : ℝ => liouville (Q + t • A + y • T)) 0) := by
    simp_rw [radial_derivative]
    exact continuous_finsetSum _ fun i _ => (slot_smooth i).continuous.mul continuous_const
  rw [radial_integral,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) (hc.intervalIntegrable _ _)]
  simp only [Function.comp_apply,G,one_smul,zero_smul,_root_.map_zero,sub_zero,div_eq_inv_mul]
  rfl

theorem localized_flux (Q A : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) :
    localizedMass Q A (realModelOneWedge ζ θ) = flux Q A θ ζ := by
  cases d with
  | zero =>
    rw [radial_integral]
    simp [liouville,power,flux]
  | succ j =>
    rw [localized_succ,flux_succ,linear_crossed]
    rfl

theorem crossed_linear (Q B A T : Alt d 2) (r : ℝ) (j : ℕ) :
    crossed Q B (r • A - T) j = r • crossed Q B A j - crossed Q B T j := by
  induction j with
  | zero => simp only [crossed,_root_.map_sub,map_smul]
  | succ j ih =>
    simp only [crossed,ih,_root_.map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_add]
    abel

theorem localized_split (Q A : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (r : ℝ) :
    localizedMass Q A (r • A - realModelOneWedge ζ θ) =
      r * (liouville (Q + A) - liouville Q) - flux Q A θ ζ := by
  rw [← radial_endpoint,← localized_flux]
  cases d with
  | zero => simp [radial_integral,liouville,power]
  | succ j =>
    rw [localized_succ,localized_succ,localized_succ,crossed_linear,
      ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,sub_div,mul_div_assoc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
