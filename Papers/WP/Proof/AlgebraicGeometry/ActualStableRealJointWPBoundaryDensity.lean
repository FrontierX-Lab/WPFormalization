import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryDefinite

/-! The determinant bound extends to singular semipositive forms by continuity. -/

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

theorem density_bound (ha : ∀ u, 0 ≤ A ![u, J u]) (hi : ∀ u v, A ![J u, J v] = A ![u, v])
    (hb : ∀ u v, 2 * ‖B ![u, v]‖ ≤ A ![u, J u] + A ![v, J v]) :
    ‖liouville B‖ ≤ densityConstant d * liouville A := by
  let g (t : ℝ) := A + t • standard d
  have hg : Tendsto g (𝓝[>] 0) (𝓝 A) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _
      (show A + (0 : ℝ) • standard d = A by simp)
  have h := (tendsto_const_nhds (x := densityConstant d)).mul
    (((liouville_continuous d).tendsto A).comp hg)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds h
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have he (u v : X) : g t ![u, v] = A ![u, v] + t * standard d ![u, v] := rfl
  have hl (u : X) : A ![u, J u] ≤ g t ![u, J u] := by
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (standard_nonneg u))
  apply density_bound_pos (A := g t)
  · intro u hu
    rw [he]
    exact add_pos_of_nonneg_of_pos (ha u) (mul_pos ht (standard_positive hu))
  · intro u v
    rw [he, he, hi, standard_rotate]
  exact fun u v => (hb u v).trans (add_le_add (hl u) (hl v))

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
