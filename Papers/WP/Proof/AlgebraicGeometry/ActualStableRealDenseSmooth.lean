import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSmoothGerms
import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSmoothingCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSmoothUnmarked

/-! Dense smooth complex fibres and compactness with a smooth unmarked extension test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)



variable {d : ℕ} (P : Pieces (families hr) d)


/-- Every stable complex curve is approximable in its atlas by smooth curves. -/
theorem smooth_approximation : SmoothApproximation hr :=
  SmoothingDensity.of_node_deformations hr (fun F z hz hn => PencilSlice.smooth_node F z hz hn)

theorem compact_from_unmarked (R : P.Pairs)
    (h₀ : 2 ≤ g → ∀ m : Ultrafilter (P.Orbits × ℕ),
      SmoothUnmarked g ↥(Ultra.finite m) (FieldOf m)) : CompactSpace P.Orbits :=
  compact_of_smooth_germs hr P R (smooth_approximation hr) h₀

theorem compact_genus_le_one (R : P.Pairs) (hg : g ≤ 1) : CompactSpace P.Orbits :=
  compact_from_unmarked hr P R (fun h => by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal
