import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakPower

/-! Local integrability of continuous weights and differentiated cutoffs. -/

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

variable {x : RealModel d} {a b : RealModel d → Alt d k} {A B : RealModel d → Alt d (k + 1)}


theorem weighted {U : Set E} {χ f : E → ℝ}
    (hχ : Test χ U) (h : ∀ y ∈ U, ContinuousAt f y) :
    Integrable (fun y => χ y * f y) := by
  have hc : Continuous (fun y => χ y * f y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact hχ.1.continuous.continuousAt.mul (h _ (hχ.2.2 hy))
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    rw [hz, Pi.zero_apply, zero_mul]
  exact hc.integrable_of_hasCompactSupport hχ.2.1.mul_right

theorem weighted_alt {U : Set E} {χ : E → ℝ}
    (hχ : Test χ U) (h : ∀ y ∈ U, ContinuousAt a y) (v : Fin k → E) :
    Integrable (fun y => χ y * a y v) :=
  weighted hχ fun _ hy =>
    (ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.continuousAt.comp (h _ hy)

theorem edge_zero {χ : E → ℝ} (hx : x ∉ tsupport χ) :
    realExteriorCutoffDerivative χ a x = 0 := by
  simp only [realExteriorCutoffDerivative, fderiv_of_notMem_tsupport ℝ hx,
    ContinuousLinearMap.zero_smulRight, ← alternatizeUncurryFinCLM_apply, _root_.map_zero]

theorem edge_integrable {U : Set E} {χ : E → ℝ} (hχ : Test χ U)
    (h : ∀ y ∈ U, Differentials a A y) (v : Fin (k + 1) → E) :
    Integrable (fun y => realExteriorCutoffDerivative χ a y v) := by
  refine ((tested_integrable hχ h v).sub
    (weighted_alt hχ (fun _ hy => (h _ hy).2.1) v)).congr ?_
  filter_upwards with y
  rw [Pi.sub_apply, tested, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, add_sub_cancel_right]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
