import Papers.WP.Proof.Analysis.Cohomology.ActualRealModelExteriorLeibniz
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHeight

/-! Frame estimates for the cutoff error and for normalized top exterior powers. -/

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

variable {d : ℕ}
local notation "E₀" => RealModel d

theorem one_wedge_pull (q : E₀ →L[ℝ] ℝ) (v : Alt d 1) (A : E₀ →L[ℝ] E₀) :
    (realModelOneWedge q v).compContinuousLinearMap A =
    realModelOneWedge (q.comp A) (v.compContinuousLinearMap A) := by
  apply ContinuousAlternatingMap.ext
  intro z
  change realModelOneWedge q v (A ∘ z) = _
  rw [realModelOneWedge_apply,realModelOneWedge_apply]
  rfl

theorem one_wedge_bound (q : E₀ →L[ℝ] ℝ) (v : Alt d 1) (A : E₀ →L[ℝ] E₀) :
    ‖(realModelOneWedge q v).compContinuousLinearMap A‖ ≤
      2 * (‖q.comp A‖ * ‖v.compContinuousLinearMap A‖) := by
  rw [one_wedge_pull,realModelOneWedge]
  refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  norm_num

theorem powers_bound (d : ℕ) {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : Alt d 2, ‖α‖ ≤ C → ‖power α j‖ ≤ B := by
  induction j with
  | zero => exact ⟨‖actualRealContinuousFormOne (RealModel d)‖,norm_nonneg _,fun _ _ => le_rfl⟩
  | succ j ih =>
    obtain ⟨B,hB,h⟩ := ih
    let T := actualRealContinuousWedge (E := RealModel d) (2 * j) 2
    refine ⟨‖T‖ * B * C,by positivity,?_⟩
    intro α hα
    refine ((T (power α j)).le_opNorm α).trans ?_
    exact mul_le_mul (((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h α hα) (norm_nonneg _)))) hα (norm_nonneg _) (by positivity)

theorem liouville_bound (d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : Alt d 2, ‖α‖ ≤ C → ‖liouville α‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := powers_bound d hC d
  let A := ContinuousAlternatingMap.apply ℝ (RealModel d) ℝ (Pi.basisFun ℝ (Fin (2 * d)))
  refine ⟨‖A‖ * B / d.factorial,by positivity,?_⟩
  intro α hα
  rw [liouville,norm_div,Real.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h α hα) (norm_nonneg _))

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
