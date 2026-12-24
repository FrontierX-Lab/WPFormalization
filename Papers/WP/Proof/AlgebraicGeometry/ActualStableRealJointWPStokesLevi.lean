import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLeviOrientation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFluxTrace

/-! A semipositive complex Hessian has a nonnegative real Liouville coefficient. -/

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


open ContinuousAlternatingMap
namespace Boundary

variable {d : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge
open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
local notation "J" => SmoothCurves.rotation d
variable {f : RealModel d → ℝ} {x : RealModel d}

theorem scalar_rotate (h : ContDiffAt ℝ ∞ f x) (u v : E) :
    extDeriv (dc J f) x ![J u, J v] = extDeriv (dc J f) x ![u, v] := by
  simp only [dc_two J h, second_directional _ _ h]
  simp only [rotation_two, map_neg]
  rw [h.isSymmSndFDerivAt (by simp) (J u) v, h.isSymmSndFDerivAt (by simp) (J v) u]
  ring

theorem scalar_trace (h : ContDiffAt ℝ ∞ f x) (u : E) :
    extDeriv (dc J f) x ![u, J u] = -(4 * π)⁻¹ *
      (dir u (dir u f) x + dir (J u) (dir (J u) f) x) := by
  change _ = -(4 * π)⁻¹ * (fderiv ℝ (fun y => fderiv ℝ f y u) x u +
    fderiv ℝ (fun y => fderiv ℝ f y (J u)) x (J u))
  simp only [dc_two J h, second_directional _ _ h]
  simp only [rotation_two, map_neg]
  ring

theorem scalar_nonnegative (h : ContDiffAt ℝ ∞ f x)
    (hp : ∀ u, dir u (dir u f) x + dir (J u) (dir (J u) f) x ≤ 0) :
    0 ≤ liouville (extDeriv (dc J f) x) := by
  refine PositiveLevi.nonneg _ (scalar_rotate h) fun u => ?_
  rw [scalar_trace h]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (hp u)

theorem scalar_split (h : ContDiffAt ℝ ∞ f x) (u v : E) :
    extDeriv (dc J f) x ![u + J v, J (u + J v)] =
      extDeriv (dc J f) x ![u, J u] + extDeriv (dc J f) x ![v, J v] -
        2 * extDeriv (dc J f) x ![u, v] := by
  have ht := scalar_rotate h v u
  simp only [dc_two J h, second_directional _ _ h] at ht ⊢
  simp only [map_add, rotation_two, map_neg, _root_.add_apply, _root_.neg_apply] at ht ⊢
  linear_combination ht

theorem scalar_equal {q : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hq : ContDiffAt ℝ ∞ q x)
    (he : ∀ u, dir u (dir u f) x + dir (J u) (dir (J u) f) x =
      dir u (dir u q) x + dir (J u) (dir (J u) q) x) :
    extDeriv (dc J f) x = extDeriv (dc J q) x := by
  have h (u : E) : extDeriv (dc J f) x ![u, J u] = extDeriv (dc J q) x ![u, J u] := by
    rw [scalar_trace hf, scalar_trace hq, he]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  have hh := h (v 0 + J (v 1))
  rw [scalar_split hf, scalar_split hq, h (v 0), h (v 1)] at hh
  linarith only [hh]


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
