import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointElliptic
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothUnmarkedStableReduction

/-! Compactness of the orbit space of any full stable atlas in the stable range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open ComplexEtale ComplexEtale.Ultra
variable {g n : ℕ} (hr : 2 < 2 * g + n)

theorem orbit_compact {d : ℕ} (P : Pieces (families hr) d) (R : P.Pairs) :
    CompactSpace P.Orbits :=
  compact_from_unmarked hr P R (fun hg m =>
    IntegralCover.stable_reduction (V := ↥(Ultra.finite m)) (K := FieldOf m) hg)

theorem Joint.actual_compact : CompactSpace (Joint.domains hr).Orbits :=
  orbit_compact hr (Joint.domains hr) (Joint.comparisons hr)

end WP.AlgebraicGeometry.MarkedCurves.StableReal
