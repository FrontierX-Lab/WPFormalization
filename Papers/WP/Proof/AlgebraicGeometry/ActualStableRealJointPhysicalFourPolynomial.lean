import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalFourCut

/-! The actual child recursion computes the four-point DM polynomial at every nonnegative length. -/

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

variable (L : Fin 4 → ℝ) (hL : ∀ i, 0 ≤ L i)

abbrev fourTail := [L 1,L 2,L 3]

theorem fourTail_get (j : Fin 3) : (fourTail L).get j = L j.succ := by
  fin_cases j <;> rfl

include hL in
theorem four_cut_channels :
    cutVolume 0 (L 0) (fourTail L) =
      ∑ j : Fin 3, (fourMarkedChannelMass (L 0) (L j.succ)).toReal := by
  rw [cutVolume,four_twoCut_vanishes _ _ rfl,add_zero]
  have hp : ∀ t ∈ fourTail L, 0 ≤ t := by simp [fourTail,hL]
  apply Finset.sum_congr rfl
  intro j _
  rw [four_oneCut_channel _ _ j (hL 0) rfl hp,fourTail_get]

include hL in
theorem four_cut_polynomial :
    cutVolume 0 (L 0) (fourTail L) =
      ∑ d ∈ WP.degreeTuples 0 4, geometricBracket (jointClasses smoothRepresentatives 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial) := by
  rw [← four_channel_polynomial L (hL 0),four_cut_channels L hL,ENNReal.toReal_sum]
  intro j _
  rw [fourMarkedChannelMass_eq _ _ (hL 0)]
  exact ENNReal.ofReal_ne_top

include hL in
theorem four_cut_seam (E : Fin 3 → (fourSurface L hL).Decomposition) :
    cutVolume 0 (L 0) (fourTail L) =
      (∫⁻ q, fourGap L hL E q ∂(fourSurface L hL).ν).toReal :=
  (four_cut_polynomial L hL).trans (four_gap_polynomial L hL E).symm


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
