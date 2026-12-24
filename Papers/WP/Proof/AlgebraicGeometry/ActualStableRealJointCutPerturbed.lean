import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryMajorant

/-! One potential dominates the entire bounded family of horizontal perturbations. -/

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

theorem perturbed_density (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (H : Height hr) (j : ℕ) {A : Alt d₀ 2} {R : ℝ} (hR : 0 ≤ R) (hA : ‖A‖ ≤ R) {B C D : ℝ} (hB :
      0 ≤ B)
    (hb : ‖(reference hr 0).localForm i x‖ ≤ B)
    (ho : ‖(smoothSlice hr 0).val.val i x‖ ≤ B)
    (hc : ∀ t, ‖fderiv ℝ Real.smoothTransition t‖ ≤ C)
    (hd : ‖N.value i x‖ ≤ D)
    {s : V → ℝ} (hs : ContDiffAt ℝ ∞ s x)
    (hh : ∀ u, dir u (dir u s) x + dir (J u) (dir (J u) s) x ≤
      -(dir u (H.value i) x) ^ 2 - ‖u‖ ^ 2) :
    let G := N.metrics.gauge 0 H
    let f := combined D (gaugeBound B C + R) (N.value i) s
    ‖liouville ((regular hr 0 (G.truncate j)).val.val i x + A)‖ ≤
      densityConstant d₀ * liouville (extDeriv (dc J f) x) := by
  have hm : 0 ≤ gaugeBound B C + R := by unfold gaugeBound; positivity
  have ht := combined_dominates hx hp H hm hd hs hh
  refine density_bound (fun u => ?_) (scalar_rotate
    (combined_smooth (N.smooth i x hx) hs D (gaugeBound B C + R))) (fun u v => ?_)
  · exact (mul_nonneg hm ((sq_nonneg _).trans (mass_axis hx hp (H.value i) u).1)).trans (ht u).2
  refine le_trans ?_ (add_le_add (ht u).2 (ht v).2)
  rw [ContinuousAlternatingMap.add_apply]
  have he := (alternating_bound hA hR u v).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mass_axis hx hp (H.value i) u).1 (mass_axis hx hp (H.value i) v).1) hR)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two).trans ?_
  have hh' := mass_regular hx hp H j hB hb ho hc u v
  dsimp only at hh'
  linarith only [hh', he]


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
