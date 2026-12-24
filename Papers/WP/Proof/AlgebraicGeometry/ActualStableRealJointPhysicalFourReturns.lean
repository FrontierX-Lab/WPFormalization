import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalChildRecursion

/-! Four real boundary lengths reduce the physical polynomial precisely to absence of returns. -/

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


def fourBoundary : BoundaryList (T₄) (0 : Fin 4) (fourTail L) where
  get := (indexAfter (fourTail L)).trans (allAfter 3)
  length_eq j := by
    rw [getElem!_pos (fourTail L) j.val (Finset.mem_range.mp j.property)]
    exact (fourTail_get L (indexAfter (fourTail L) j)).symm

theorem four_exit_formula (σ : (T₄).Reps) (j : Fin 3) :
    (destinationFibre (S := T₄) hL four_dim_positive (0 : Fin 4) σ (allAfter 3 j)).toReal =
      oneCutVolume 0 (L 0) (fourTail L) j :=
  destinationFibre_child (S := T₄) hL four_dim_positive (0 : Fin 4) σ (fourBoundary L hL)
    ((indexAfter (fourTail L)).symm j)

theorem four_actualWP (σ : (T₄).Reps) :
    (actualWPModuliMeasure 0 4 L Set.univ).toReal =
      (∑ d ∈ WP.degreeTuples 0 4, geometricBracket (jointClasses smoothRepresentatives 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) +
      (interiorMass (S := T₄) hL four_dim_positive (0 : Fin 4) σ).toReal := by
  rw [← four_cut_polynomial L (fun i => (hL i).le),cutVolume,four_twoCut_vanishes _ _ rfl,
    add_zero]
  refine (actualWP_grouped_real (S := T₄) hL four_dim_positive (0 : Fin 4) σ
    (allAfter 3)).trans ?_
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => four_exit_formula L hL σ j)

theorem four_volume_iff_no_bend (σ : (T₄).Reps) :
    ((actualWPModuliMeasure 0 4 L Set.univ).toReal =
      ∑ d ∈ WP.degreeTuples 0 4, geometricBracket (jointClasses smoothRepresentatives 0 4) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) ↔
      IsEmpty (census (S := T₄) hL four_dim_positive (0 : Fin 4) σ).Bend := by
  have hf := actualWPModuliMeasure_finite (T₄).g (T₄).n (T₄).L (T₄).hs (T₄).hp
  rw [actualWP_grouped (S := T₄) hL four_dim_positive (0 : Fin 4) σ] at hf
  rw [four_actualWP L hL σ,add_eq_left,ENNReal.toReal_eq_zero_iff,
    or_iff_left (ENNReal.add_ne_top.mp hf).2,interiorMass_zero_iff]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
