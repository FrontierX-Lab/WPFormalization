import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDiskSystem
import Mathlib.Geometry.Manifold.Diffeomorph

/-! A disk atlas on the literal complex points of a stable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

@[ext] structure Surface (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n) where
  point : Point C.prestable.curve
  ground : point ≫ C.prestable.projection = 𝟙 G₀

namespace Surface

local notation "p₀" => C.prestable.projection
variable {hr} {C}

variable (hr) (D E : Disk C.prestable.projection)

open Classical in
def parametrization (z : ℂ) : Surface hr C :=
  if h : z ∈ ball (0 : ℂ) D.r then ⟨D.point z, D.ground_eq (ball_subset_closedBall h)⟩
  else ⟨D.point 0, D.ground_eq (mem_closedBall_self D.pos.le)⟩

theorem param_point {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    (parametrization hr D z).point = D.point z := by
  rw [parametrization, dite_eq_left hz]

open Classical in
def coordinate (x : Surface hr C) : ℂ := if h : D.inner x.point then h.choose else 0

theorem coordinate_spec {x : Surface hr C} (h : D.inner x.point) :
    coordinate hr D x ∈ ball (0 : ℂ) D.r ∧ D.point (coordinate hr D x) = x.point := by
  rw [coordinate, dite_eq_left h]
  exact h.choose_spec

def localEquiv : PartialEquiv (Surface hr C) ℂ where
  toFun := coordinate hr D
  invFun := parametrization hr D
  source := {x | D.inner x.point}
  target := ball (0 : ℂ) D.r
  map_source' _ h := (coordinate_spec hr D h).1
  map_target' z hz := ⟨z, hz, (param_point hr D hz).symm⟩
  left_inv' x h := by
    obtain ⟨hu, he⟩ := coordinate_spec hr D (x := x) h
    exact Surface.ext ((param_point hr D hu).trans he)
  right_inv' z hz := by
    have hm : D.inner (parametrization hr D z).point := ⟨z, hz, (param_point hr D hz).symm⟩
    obtain ⟨hu, he⟩ := coordinate_spec hr D hm
    exact D.inj (ball_subset_closedBall hu) (ball_subset_closedBall hz)
      (he.trans (param_point hr D hz))

theorem transition_domain :
    ((localEquiv hr D).symm.trans (localEquiv hr E)).source = D.overlap E := by
  ext z
  change (z ∈ ball (0 : ℂ) D.r ∧ E.inner (parametrization hr D z).point) ↔ _
  constructor
  · rintro ⟨hz, w, hw, he⟩
    exact ⟨hz, w, hw, (he.trans (param_point hr D hz)).symm⟩
  rintro ⟨hz, w, hw, he⟩
  exact ⟨hz, w, hw, he.symm.trans (param_point hr D hz).symm⟩

theorem analytic_transition {z : ℂ}
    (hz : z ∈ ((localEquiv hr D).symm.trans (localEquiv hr E)).source) :
    AnalyticAt ℂ ((localEquiv hr D).symm.trans (localEquiv hr E)) z := by
  rw [transition_domain] at hz
  apply (D.transfer_analytic E hz).congr
  filter_upwards [(D.overlap_open E).eventually_mem hz] with w hw
  have h := hw
  rw [← transition_domain hr D E] at h
  obtain ⟨hu, he⟩ := coordinate_spec hr E (x := parametrization hr D w) h.2
  exact D.transfer_eq E hw.1 hu ((param_point hr D hw.1).symm.trans he.symm)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
