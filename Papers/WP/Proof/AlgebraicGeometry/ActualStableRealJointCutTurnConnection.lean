import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnHorizontal

/-! Invariant connections on the finite-dimensional length and twist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory Set
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open ComplexEtale Boundary
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

variable {d : ℕ}
local notation "V" => RealModel d

variable {A : RealModel d →L[ℝ] RealModel d}
    {b : RealModel d → RealModel d →L[ℝ] ℝ} {x : RealModel d} {U : Set (RealModel d)}
local notation "Cov" => V →L[ℝ] ℝ


theorem averaged_connection (h : ∀ v, A (A v) = 0) (ho : IsOpen U) (hx : x ∈ U)
    (hb : ∀ y ∈ U, ∀ t, ContDiffAt ℝ ∞ b (linearTurn A t y))
    (hn : ∀ y ∈ U, ∀ t, b (linearTurn A t y) (A (linearTurn A t y)) = 1)
    (hp : Function.Periodic (moved A b x) 1) :
    ContDiffAt ℝ ∞ (flat (mean A b)) x ∧ flat (mean A b) x ![A x] = 1 ∧
      ∀ v, extDeriv (flat (mean A b)) x ![A x, v] = 0 := by
  have hs := mean_smooth ho hx hb
  have he (y) (hy : y ∈ U) := unit_mean h (moved_continuous (hb y hy)) (hn y hy)
  exact ⟨flat_smooth hs, he _ hx,
    horizontal hs (mean_invariant h (moved_continuous (hb x hx)) hp)
      (Filter.eventually_of_mem (ho.mem_nhds hx) he)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
