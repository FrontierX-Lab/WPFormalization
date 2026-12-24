import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCore

/-! A marked disk covering, with enough room to vary every chart. -/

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

omit [Smooth C.prestable.projection] in
theorem cover (u : Surface hr C) :
    ∃ i, ∃ z ∈ ball (0 : ℂ) (r i), (p i) z = u := by
  obtain ⟨i, z, hz, he⟩ := S.covers ⟨u.point, u.ground⟩
  have h : z ∈ ball (0 : ℂ) (r i) := (S.disk i).half_small
    (ball_subset_closedBall (ball_subset_ball (S.disk i).bump.rIn_lt_rOut.le hz))
  exact ⟨i, z, h, Surface.ext
    ((param_point hr _ (ball_subset_ball (S.disk i).small_lt.le h)).trans he)⟩

local notation "read" => coordinate hr (C := C) (S.disk i)

theorem local_read (hz : z ∈ ball 0 (r i)) :
    Tendsto (read) (𝓝 ((p i) z)) (𝓝 z) ∧ ∀ᶠ y in 𝓝 ((p i) z), (p i) ((read) y) = y := by
  let e := diskChart hr C (S.disk i)
  have h : z ∈ e.target := ball_subset_ball (S.disk i).small_lt.le hz
  have h' := e.map_target h
  have ht := e.continuousAt h' |>.tendsto
  rw [e.right_inv h] at ht
  exact ⟨ht, (e.open_source.eventually_mem h').mono fun _ hy => e.left_inv hy⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
