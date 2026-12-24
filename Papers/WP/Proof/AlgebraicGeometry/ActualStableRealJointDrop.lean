import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRealDivisors
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGermProjection

/-! A compact presentation of the actual stabilization by forgetting the first marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open Forget Pieces
open Clutch.Contract (stableSystem)
open Collision (stable_succ)
namespace Drop

local notation "hr₁" => stable_succ hr

theorem select : ∃ s : ∀ i : Index (families hr₁),
    Shrink (domains hr₁ i).coordinates.domain (domains hr₁ i).x,
    Nonempty (Projection (stableSystem hr) (smaller (domains hr₁) s) (domains hr)) :=
  project hr (stableSystem hr) (domains hr₁) (domains hr) (atlas hr)

def source : Pieces (families hr₁) (WP.dimension g (n + 1)) :=
  smaller (domains hr₁) (select hr).choose

def logFrames : (source hr).DetFrames := frames hr₁

def arrows : (source hr).Pairs := (source hr).pairs (atlas hr₁) hr₁

def forget : Projection (stableSystem hr) (source hr) (domains hr) :=
  (select hr).choose_spec.some

theorem compact : CompactSpace (source hr).Orbits :=
  orbit_compact hr₁ (source hr) (arrows hr)

theorem finite : ∃ M, Nonempty ((source hr).FiniteCover M) := by
  let _ := compact hr
  exact (source hr).finite_cover (arrows hr)

def cover : (source hr).FiniteCover (finite hr).choose := (finite hr).choose_spec.some

theorem finite_base : ∃ N, Nonempty ((domains hr).FiniteCover N) := by
  let _ := actual_compact hr
  exact (domains hr).finite_cover (comparisons hr)

def baseCover : (domains hr).FiniteCover (finite_base hr).choose :=
  (finite_base hr).choose_spec.some

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
