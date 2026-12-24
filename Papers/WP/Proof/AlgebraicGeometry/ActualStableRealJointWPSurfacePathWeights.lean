import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAll
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGermSameLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTotalTransition

/-! The canonical disk weights as a fixed set of smooth functions on a compact fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
  (S : System (Drop.forget hr) C) (i j : Fin S.size) {z : ℂ}
local notation "p" i:max => parametrization hr (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))

def weights (x : Surface hr C) : Model S.size :=
  fun k => ((S.disk k).cutoff x.point / S.total x.point : ℝ)

omit [Smooth C.prestable.projection] in
theorem weights_sum (x : Surface hr C) : ∑ k, weights S x k = 1 := by
  simp only [weights, ← Complex.ofReal_sum, ← Finset.sum_div]
  change ((S.total x.point / S.total x.point : ℝ) : ℂ) = 1
  rw [div_self (S.total_pos x.ground).ne', Complex.ofReal_one]

omit [Smooth C.prestable.projection] in
theorem weights_at (hz : z ∈ ball 0 (r i)) :
    weights S ((p i) z) j = (S.weight i j z : ℂ) := by
  rw [weights, param_point hr _ (ball_subset_ball (S.disk i).small_lt.le hz),
    S.weight_at i j hz]

omit [Smooth C.prestable.projection] in
theorem weights_regular (hz : z ∈ ball 0 (r i)) :
    ContDiffAt ℝ ∞ (weights S ∘ p i) z := by
  apply (show ContDiffAt ℝ ∞ (fun w => fun k => (S.weight i k w : ℂ)) z from
    contDiffAt_pi.mpr fun k => Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (S.weight_smooth i k).contDiffAt).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.eventually_mem hz] with y hy
  exact funext fun k => weights_at S i k hy

omit [Smooth C.prestable.projection] in
theorem weights_visit (hz : z ∈ ball 0 (r i)) :
    (∀ᶠ w in 𝓝 z, weights S ((p i) w) j = 0) ∨
      ∃ v ∈ ball (0 : ℂ) (r j), (p i) z = (p j) v := by
  by_cases hc : ∃ v ∈ closedBall (0 : ℂ) (S.disk j).bump.rOut,
      (S.disk i).point z = (S.disk j).point v
  · obtain ⟨v,hv,he⟩ := hc
    have hv' := (S.disk j).half_small hv
    right
    exact ⟨v,hv',Surface.ext ((param_point hr _ (ball_subset_ball (S.disk i).small_lt.le hz)).trans
      (he.trans (param_point hr _ (ball_subset_ball (S.disk j).small_lt.le hv')).symm))⟩
  push Not at hc
  have h := ball_subset_ball (S.disk i).small_lt.le hz
  let _ := C.prestable.proper
  left
  filter_upwards [isOpen_ball.eventually_mem h, (S.disk i).cutoff_avoid (S.disk j) h hc]
    with y hy he
  rw [weights, param_point hr _ hy, show (S.disk j).cutoff ((S.disk i).point y) = 0 from he,
    zero_div, Complex.ofReal_zero]

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
