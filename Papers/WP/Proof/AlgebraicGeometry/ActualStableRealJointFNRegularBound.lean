import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNBound

/-! A uniform frame estimate for all regularized curvature forms on smooth parameters. -/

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

namespace Gauge

variable {hr} (G : Gauge hr)

theorem differential (L : Fin n → ℝ) (j : ℕ) (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    (regular hr L (G.truncate j)).val.val i x =
      (smoothSlice hr L).val.val i x +
        (realModelOneWedge (fderiv ℝ (G.weight j i) x) (G.form i x) +
          G.weight j i x • extDeriv (G.form i) x) := by
  change (smoothSlice hr L).val.val i x +
    ((charts hr).C.differential 1 (G.truncate j)).val i x = _
  rw [(charts hr).C.differential_apply _ i hx.1]
  have he : (G.truncate j).val i =ᶠ[𝓝 x] fun z => G.weight j i z • G.form i z :=
    G.value_near j i hx
  rw [he.extDeriv_eq,realModel_extDeriv_fun_smul _ _ _
    (((G.weight_smooth j i).contDiffAt ((smooth_open hr i).mem_nhds hx)).differentiableAt
      (by simp))
    (((G.form_smooth i).contDiffAt ((smooth_open hr i).mem_nhds hx)).differentiableAt
      (by simp))]

theorem regular_bound {B C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ C)
    (L : Fin n → ℝ) (j : ℕ) (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) (A : V →L[ℝ] V)
    (h₁ : ‖((smoothSlice hr L).val.val i x).compContinuousLinearMap A‖ ≤ B)
    (h₂ : ‖(extDeriv (G.form i) x).compContinuousLinearMap A‖ ≤ B)
    (h₃ : ‖(fderiv ℝ (G.height i) x).comp A‖ *
      ‖(G.form i x).compContinuousLinearMap A‖ ≤ B) :
    ‖((regular hr L (G.truncate j)).val.val i x).compContinuousLinearMap A‖ ≤
      B + (2 * (C * B) + B) := by
  let R := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ) A
  rw [G.differential L j i hx]
  change ‖R (_ + (_ + _))‖ ≤ _
  rw [map_add,map_add,map_smul]
  apply (norm_add_le _ _).trans
  refine add_le_add h₁ ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · refine (one_wedge_bound _ _ A).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mul_le_mul_of_nonneg_right (G.weight_derivative hc j i hx A) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ hC
  rw [norm_smul,Real.norm_eq_abs,weight,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans h₂

end Gauge

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
