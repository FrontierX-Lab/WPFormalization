import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalReal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourOrbit

/-! The actual defect on four boundary components is a signed sum of normalized orbit masses. -/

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
local notation "σ₄" => sampleRepresentation (T₄)

theorem four_dim_positive : 0 < pantsDimension 0 4 := by decide

def fourExit (j : Fin 3) : ℝ≥0∞ :=
  destinationFibre (S := T₄) hL four_dim_positive (0 : Fin 4) σ₄ ((allAfter 3) j)

def fourReturn : ℝ≥0∞ :=
  interiorMass (S := T₄) hL four_dim_positive (0 : Fin 4) σ₄

theorem four_volume_defect :
    (actualWPModuliMeasure 0 4 L Set.univ).toReal -
      (∑ d ∈ WP.degreeTuples 0 4, geometricBracket (jointClasses smoothRepresentatives 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) =
      (∑ j : Fin 3, ((fourExit L hL j).toReal -
        (fourMarkedChannelMass (L 0) (L j.succ)).toReal)) + (fourReturn L hL).toReal := by
  have hm : (actualWPModuliMeasure 0 4 L Set.univ).toReal =
      (∑ j, (fourExit L hL j).toReal) + (fourReturn L hL).toReal :=
    actualWP_grouped_real (S := T₄) hL four_dim_positive (0 : Fin 4) σ₄ (allAfter 3)
  rw [← four_channel_polynomial L (hL 0).le,hm,ENNReal.toReal_sum
    (fun _ _ => by rw [fourMarkedChannelMass_eq _ _ (hL 0).le]; exact ENNReal.ofReal_ne_top),
    Finset.sum_sub_distrib]
  ring


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
