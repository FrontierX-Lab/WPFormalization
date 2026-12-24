import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryComparison

/-! Comparing the two densities in a normalized positive frame. -/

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

namespace Boundary
open SmoothCurves SmoothCurves.PositiveLevi Matrix
open scoped MatrixOrder ComplexOrder

variable {d : ℕ} {A B : Alt d 2}
local notation "J" => SmoothCurves.rotation d
local notation "X" => RealModel d

theorem density_bound_pos (ha : ∀ u : X, u ≠ 0 → 0 < A ![u, J u])
    (hi : ∀ u v, A ![J u, J v] = A ![u, v])
    (hb : ∀ u v, 2 * ‖B ![u, v]‖ ≤ A ![u, J u] + A ![v, J v]) :
    ‖liouville B‖ ≤ densityConstant d * liouville A := by
  have hn : 0 ≤ liouville A := by
    apply PositiveLevi.nonneg A hi
    intro u
    by_cases hu : u = 0
    · subst u
      rw [map_zero]
      linarith [swap_pair A 0 0]
    exact (ha u hu).le
  obtain ⟨e, he, hj⟩ := normalize_levi ha hi
  let U := B.compContinuousLinearMap e.symm.toContinuousLinearMap
  have hs (u : X) : A ![e.symm u, J (e.symm u)] = standard d ![u, J u] := by
    rw [he]
    change standard d (e ∘ ![e.symm u, J (e.symm u)]) = _
    have h : e ∘ ![e.symm u, J (e.symm u)] = ![u, J u] := by
      funext i
      fin_cases i <;> simp [hj]
    rw [h]
  have hc : ‖liouville U‖ ≤ densityConstant d := by
    apply standard_density
    intro u v
    have h := hb (e.symm u) (e.symm v)
    rw [hs, hs] at h
    change 2 * ‖B (e.symm ∘ ![u, v])‖ ≤ _
    rw [show e.symm ∘ ![u, v] = ![e.symm u, e.symm v] by funext i; fin_cases i <;> rfl]
    exact h
  have hu : U.compContinuousLinearMap e.toContinuousLinearMap = B := by
    ext w
    change B (e.symm ∘ e ∘ w) = _
    rw [show e.symm ∘ e ∘ w = w by funext i; exact e.symm_apply_apply _]
  have hd : liouville A = e.toContinuousLinearMap.det := by
    rw [he, liouville_pullback, liouville_standard, mul_one]
  rw [← hu, liouville_pullback, ← hd, norm_mul, Real.norm_of_nonneg hn, mul_comm]
  exact mul_le_mul_of_nonneg_right hc hn

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
