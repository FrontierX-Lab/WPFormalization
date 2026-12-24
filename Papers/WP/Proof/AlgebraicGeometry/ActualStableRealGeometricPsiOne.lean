import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedReadWeights
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedInitial

/-! The actual genus-one cotangent number. The scaling in the curvature calculation
is the one read on the geometric affine charts at the marked section. -/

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


theorem frame_scaling : OneMarked.Scaling OneMarked.frame := by
  intro i j x y a
  exact OneMarked.scalar_equations a

theorem actual_one : actualMixed (g := 1) (n := 1) (by decide) 0 (fun _ => 1) = 1 / 24 :=
  OneMarked.mixed_of_scaling OneMarked.frame frame_scaling

theorem geometricPsi_base_one : geometricPsi 1 [1] = 1 / 24 :=
  OneMarked.initial_of_scaling OneMarked.frame frame_scaling


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
