import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryAxis

/-! A uniform two-direction bound on all truncated curvatures in the actual gauge. -/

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

def gaugeBound (B C : ℝ) := B + (C ^ 2 + 2 * (1 + B ^ 2)) + 1

theorem mass_regular (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (H : Height hr) (j : ℕ) {B C : ℝ} (hB : 0 ≤ B)
    (hb : ‖(reference hr 0).localForm i x‖ ≤ B)
    (ho : ‖(smoothSlice hr 0).val.val i x‖ ≤ B)
    (hc : ∀ t, ‖fderiv ℝ Real.smoothTransition t‖ ≤ C) (u v : V) :
    let G := N.metrics.gauge 0 H
    let T := axisMass (N.value i) (H.value i) x
    2 * ‖(regular hr 0 (G.truncate j)).val.val i x ![u,v]‖ ≤
      gaugeBound B C * T u + gaugeBound B C * T v := by
  intro G T
  have hu := mass_axis hx hp (H.value i) u
  have hv := mass_axis hx hp (H.value i) v
  have h₁ := (alternating_bound ho hB u v).trans
    (mul_le_mul_of_nonneg_left (add_le_add hu.1 hv.1) hB)
  have h₂ := wedge_product_bound (mass_transition hx hp G j hc)
    (mass_connection hx hp (H.value i) hb) u v
  have h₃ := (semipositive_diagonal hx hp u v).trans (add_le_add hu.2.2.2 hv.2.2.2)
  have h₄ := cutoff_estimate_pair (Real.smoothTransition.nonneg ((j : ℝ) - G.height i x))
    (Real.smoothTransition.le_one _) h₁ h₂ h₃
  have he : extDeriv (G.form i) x =
      N.metrics.curvature 0 i x - (smoothSlice hr 0).val.val i x := by
    rw [show G.form i = (Ψ).difference i from rfl,(Ψ).derivative i hx,
      N.metrics.connections.derivative 0 i hx]
    rfl
  rw [G.differential 0 j i hx,he]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, smul_eq_mul,
    N.curvature_apply i hx]
  refine h₄.trans ?_
  change B * (T u + T v) + (C ^ 2 + 2 * (1 + B ^ 2)) * (T u + T v) +
    (T u + T v) ≤ _
  unfold gaugeBound
  exact le_of_eq (by ring)


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
