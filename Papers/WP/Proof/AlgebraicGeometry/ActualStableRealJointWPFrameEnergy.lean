import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDiagonalEnergy

/-! Sharp determinant weight for the square of a derivative in a nodal chart. -/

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

namespace Poincare.Patch
variable {d : ℕ} {S : Set (RealModel d)} (P : Patch S)
local notation "E" => RealModel d

theorem frame_jacobian (x : E) :
    (P.frame x).det =
      ((P.deriv x).symm.toContinuousLinearMap.comp (complexify d).toContinuousLinearMap).det *
      (diagonal P.punctured (P.coord x)).det := by
  let D := (diagonal P.punctured (P.coord x)).toLinearMap
  let e := (complexify d).symm.toLinearEquiv
  let U := ((P.deriv x).symm.toContinuousLinearMap.comp
    (complexify d).toContinuousLinearMap).toLinearMap
  have he : (P.frame x).toLinearMap = U.comp
      (e.toLinearMap.comp (D.comp e.symm.toLinearMap)) := by
    apply LinearMap.ext
    intro y
    change (P.deriv x).symm (D (complexify d y)) =
      (P.deriv x).symm (complexify d ((complexify d).symm (D (complexify d y))))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.det, he, LinearMap.det_comp, LinearMap.det_conj]

theorem energy_bound {x : E} (hx : x ∈ S) (T : E →L[ℝ] ℝ)
    {B C : ℝ} (hb : ‖T.comp (P.frame x)‖ ≤ B)
    (hc : ‖(P.deriv x).toContinuousLinearMap‖ ≤ C) :
    ‖T‖ ^ 2 * |(diagonal P.punctured (P.coord x)).det| ≤
      (B * (‖(complexify d).symm.toContinuousLinearMap‖ * (3 ^ d * C))) ^ 2 := by
  have hb₀ := (norm_nonneg _).trans hb
  have hc₀ := (norm_nonneg _).trans hc
  obtain ⟨a, ha, h⟩ := diagonal_energy P.punctured (P.chart hx)
  have hu : ‖a • T‖ ≤ B * (‖(complexify d).symm.toContinuousLinearMap‖ * (3 ^ d * C)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    obtain ⟨v, hv, h'⟩ := h (P.deriv x u)
    let L := (complexify d).symm.toContinuousLinearMap
    have he : P.frame x (L v) = a • u := by
      change (P.deriv x).symm (diagonal P.punctured (P.coord x)
        (complexify d ((complexify d).symm v))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, hv, map_smul,
        ContinuousLinearEquiv.symm_apply_apply]
    change ‖a • T u‖ ≤ _
    rw [← map_smul, ← he]
    refine ((T.comp (P.frame x)).le_opNorm (L v)).trans ?_
    rw [mul_assoc B]
    refine mul_le_mul hb ((L.le_opNorm v).trans ?_) (norm_nonneg _) hb₀
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h'.trans ?_) (norm_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (((P.deriv x).toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  rw [ha, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

end Poincare.Patch

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
