import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNoBend
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalFourReturns
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCommonCohomology

/-! Measure of the four-holed sphere from the three actual one-cuff quotients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

variable (L : Fin 4 → ℝ) (hL : ∀ i, 0 < L i)

local notation "T₄" => fourSurface L (fun i => le_of_lt (hL i))


theorem four_no_bend (σ : (T₄).Reps) :
    IsEmpty (census (S := T₄) hL four_dim_positive (0 : Fin 4) σ).Bend :=
  Trinion.no_bend_rank_one (S := T₄) hL four_dim_positive (0 : Fin 4) σ rfl (show 1 < 4 by decide)

include hL in
theorem four_volume_positive :
    (actualWPModuliMeasure 0 4 L Set.univ).toReal =
      ∑ d ∈ WP.degreeTuples 0 4, geometricBracket (cohomologyData 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial) := by
  rw [← cohomologyData_unique_family smoothRepresentatives]
  exact (four_volume_iff_no_bend L hL (sampleRepresentation (T₄))).mpr
    (four_no_bend L hL _)

include hL in
theorem four_volume_value :
    (actualWPModuliMeasure 0 4 L Set.univ).toReal =
      2 * Real.pi ^ 2 + ∑ j, L j ^ 2 / 2 :=
  (four_volume_positive L hL).trans (four_polynomial_atlas _ cohomologyData_atlas L)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
