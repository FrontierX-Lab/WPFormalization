import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPZeroChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMeasure

/-! Integration of the actual marked cusp form in every stable type. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


open Holonomy.Goldman.Periods

theorem actual_cusp_volume :
    let D := cohomologyData g n
    HasCuffClass hr D ∧ (actualWPModuliMeasure g n 0 univ).toReal =
      D.integral (D.wpClass ^ WP.dimension g n) / (WP.dimension g n).factorial := by
  intro D
  have hc := actual_cuff_class hr
  have hm := zero_chart hr
  refine ⟨hc, ?_⟩
  have he := (volume_on_joint_atlas hr _ cohomologyData_atlas _ 0 hm).2
  rw [← map_actualWPStableModuliEquiv, Measure.map_apply
    (actualWPStableModuliEquiv g n 0 hr (fun _ => le_rfl)).measurable MeasurableSet.univ,
    preimage_univ] at he
  refine he.trans ?_
  rw [← physical_shifted_class_integral_eq_boundary_polynomial _ hr]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
