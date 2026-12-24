import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalReturnBound

/-! A finite exact remainder on every positive surface with two or more pants curves. -/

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

variable (g : ℕ) (x : ℝ) (L : List ℝ) (hd : 0 < pantsDimension g (L.length + 1))
    (hx : 0 < x) (hL : ∀ y ∈ L, 0 < y)

variable (hr : 1 < pantsDimension g (L.length + 1))

local notation "Y₀" => listSurface g x L hd hx hL
local notation "h₀" => listSurface_pos g x L hd hx hL
local notation "σ₀" => sampleRepresentation (Y₀)
local notation "B₀" => listBoundary g x L hd hx hL

theorem actualWP_missing :
    (volumeAt (g,x :: L)).toReal +
      missingMass h₀ hd (0 : Fin (L.length + 1)) σ₀ hr B₀ = cutVolume g x L := by
  rw [actualWP_child_sum g x L hd hx hL,add_assoc,cutVolume]
  exact congrArg (_ + ·) (twoCut_detected h₀ hd (0 : Fin (L.length + 1)) σ₀ hr B₀)

include hd hx hL hr in
theorem actualWP_cut_le :
    (volumeAt (g,x :: L)).toReal ≤ cutVolume g x L := by
  rw [← actualWP_missing g x L hd hx hL hr]
  exact le_add_of_nonneg_right (missingMass_nonneg _ _ _ _ _ _)

include hd hx hL hr in
theorem actualWP_raw_le (hg : 0 < g) : mass g (x :: L) ≤ rawPieces g x L := by
  rw [← volumeAt_mass,physicalRaw_scale hg]
  exact mul_le_mul_of_nonneg_left (actualWP_cut_le g x L hd hx hL hr)
    (List.prod_pos (by simpa [hx] using hL)).le

theorem actualWP_recursion_iff :
    (volumeAt (g,x :: L)).toReal = cutVolume g x L ↔
      ∀ k : Kind g L, 0 < typeVolume g x L k →
        k ∈ Set.range (returnKind h₀ hd (0 : Fin (L.length + 1)) σ₀ hr B₀) := by
  rw [← actualWP_missing g x L hd hx hL hr,eq_comm,add_eq_left,missingMass_zero_iff]
  rfl


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
