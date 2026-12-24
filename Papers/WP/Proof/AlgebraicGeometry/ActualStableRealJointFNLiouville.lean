import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNStandard
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNApproximation

/-! Top exterior densities and the Liouville determinant in real curve coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)
open ComplexEtale.Collision
variable {d e : ℕ}

def liouville (α : Alt d 2) : ℝ :=
  power α d (Pi.basisFun ℝ (Fin (2 * d))) / d.factorial

theorem power_continuous (d j : ℕ) : Continuous (fun α : Alt d 2 => power α j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    exact ((actualRealContinuousWedge (2 * j) 2).continuous.comp ih).clm_apply continuous_id

theorem liouville_continuous (d : ℕ) : Continuous (liouville (d := d)) :=
  ((power_continuous d d).eval continuous_const).div_const _

theorem liouville_standard (d : ℕ) : liouville (standard d) = 1 := by
  rw [liouville,standard_value,div_self]
  exact_mod_cast Nat.factorial_ne_zero d

theorem liouville_pullback (α : Alt d 2) (A : RealModel d →L[ℝ] RealModel d) :
    liouville (α.compContinuousLinearMap A) = A.det * liouville α := by
  let b := Pi.basisFun ℝ (Fin (2 * d))
  rw [liouville,power_pullback]
  change power α d (A.toLinearMap ∘ b) / _ = _
  have h : FibreCharts.orientation d (A.toLinearMap ∘ b) = A.det := by
    change b.det (A.toLinearMap ∘ b) = _
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  conv_lhs => lhs; rw [FibreCharts.top_tensor (power α d)]
  rw [ContinuousAlternatingMap.smul_apply,h,smul_eq_mul,mul_comm,liouville,mul_div_assoc]

theorem jacobian_of_darboux (α : Alt d 2) (A K : RealModel d →L[ℝ] RealModel d)
    (hK : |K.det| = 1) (ha : 0 ≤ liouville α)
    (h : α.compContinuousLinearMap A = (standard d).compContinuousLinearMap K) :
    |A.det| * liouville α = 1 := by
  have e := congrArg liouville h
  rw [liouville_pullback,liouville_pullback,liouville_standard,mul_one] at e
  rw [← abs_of_nonneg ha, ← abs_mul,e,hK]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
