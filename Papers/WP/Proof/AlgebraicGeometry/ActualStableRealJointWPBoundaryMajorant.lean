import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryDensity

/-! A bounded potential dominates the entire sequence of truncated top forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀
local notation "Ψ" => (N.metrics.connections.potential 0)

theorem combined_dominates (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (H : Height hr) {M D : ℝ} (hm : 0 ≤ M) (hd : ‖N.value i x‖ ≤ D)
    {s : V → ℝ} (hs : ContDiffAt ℝ ∞ s x)
    (hh : ∀ u, dir u (dir u s) x + dir (J u) (dir (J u) s) x ≤
      -(dir u (H.value i) x) ^ 2 - ‖u‖ ^ 2) (u : V) :
    let f := combined D M (N.value i) s
    dir u (dir u f) x + dir (J u) (dir (J u) f) x ≤ 0 ∧
    M * axisMass (N.value i) (H.value i) x u ≤ extDeriv (dc J f) x ![u, J u] := by
  intro f
  have ht := combined_trace hm (N.smooth i x hx) hs hd u (trace_nonpositive hx hp u) (hh u)
  have hn := (sq_nonneg _).trans (mass_axis hx hp (H.value i) u).1
  refine ⟨ht.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hn),?_⟩
  rw [scalar_trace (combined_smooth (N.smooth i x hx) hs D M)]
  refine le_trans ?_ (mul_le_mul_of_nonpos_left ht (show -(4 * π)⁻¹ ≤ 0 by
    exact neg_nonpos.mpr (by positivity)))
  apply le_of_eq
  field_simp

theorem truncated_density (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (H : Height hr) (j : ℕ) {B C D : ℝ} (hB : 0 ≤ B)
    (hb : ‖(reference hr 0).localForm i x‖ ≤ B)
    (ho : ‖(smoothSlice hr 0).val.val i x‖ ≤ B)
    (hc : ∀ t, ‖fderiv ℝ Real.smoothTransition t‖ ≤ C)
    (hd : ‖N.value i x‖ ≤ D)
    {s : V → ℝ} (hs : ContDiffAt ℝ ∞ s x)
    (hh : ∀ u, dir u (dir u s) x + dir (J u) (dir (J u) s) x ≤
      -(dir u (H.value i) x) ^ 2 - ‖u‖ ^ 2) :
    let G := N.metrics.gauge 0 H
    let f := combined D (gaugeBound B C) (N.value i) s
    ‖liouville ((regular hr 0 (G.truncate j)).val.val i x)‖ ≤
      densityConstant d₀ * liouville (extDeriv (dc J f) x) := by
  have hm : 0 ≤ gaugeBound B C := by unfold gaugeBound; positivity
  have ht := combined_dominates hx hp H hm hd hs hh
  refine density_bound (fun u => ?_) (scalar_rotate
    (combined_smooth (N.smooth i x hx) hs D (gaugeBound B C))) (fun u v => ?_)
  · exact (mul_nonneg hm ((sq_nonneg _).trans (mass_axis hx hp (H.value i) u).1)).trans (ht u).2
  exact (mass_regular hx hp H j hB hb ho hc u v).trans (add_le_add (ht u).2 (ht v).2)


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
