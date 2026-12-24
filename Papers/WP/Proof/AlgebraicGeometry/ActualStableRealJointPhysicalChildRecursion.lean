import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitTransport

/-! Identify all exterior terms on positive surfaces, leaving only the true return integral. -/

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

def indexAfter (L : List ℝ) : Other L ≃ Fin L.length where
  toFun j := ⟨j.val,Finset.mem_range.mp j.property⟩
  invFun j := ⟨j.val,Finset.mem_range.mpr j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation "Y₀" => listSurface g x L hd hx hL
local notation "h₀" => listSurface_pos g x L hd hx hL
local notation "σ₀" => sampleRepresentation (Y₀)

def listBoundary : BoundaryList (Y₀) (0 : Fin (L.length + 1)) L where
  get := (indexAfter L).trans (allAfter L.length)
  length_eq j := by
    rw [getElem!_pos L j.val (Finset.mem_range.mp j.property)]
    rfl

theorem exitAt_eq (j : Fin L.length) :
    exitAt g x L hd hx hL j = oneCutVolume g x L j :=
  destinationFibre_child h₀ hd (0 : Fin (L.length + 1)) σ₀ (listBoundary g x L hd hx hL)
    ((indexAfter L).symm j)

include hd hx hL in
theorem oneCutVolume_pos (j : Fin L.length) : 0 < oneCutVolume g x L j := by
  rw [← exitAt_eq g x L hd hx hL]
  exact exitAt_pos g x L hd hx hL j

theorem actualWP_child_sum :
    (volumeAt (g,x :: L)).toReal =
      (∑ j, oneCutVolume g x L j) + returnAt g x L hd hx hL := by
  rw [listSurface_volume g x L hd hx hL]
  simp_rw [exitAt_eq]

theorem cutVolume_return :
    (volumeAt (g,x :: L)).toReal - cutVolume g x L =
      returnAt g x L hd hx hL - twoCutVolume g x L := by
  rw [actualWP_child_sum g x L hd hx hL,cutVolume]
  ring

include hd hx hL in
theorem physical_recursion_iff (hg : 0 < g) :
    mass g (x :: L) = rawPieces g x L ↔ returnAt g x L hd hx hL = twoCutVolume g x L := by
  have hp : 0 < (x :: L).prod := List.prod_pos (by simpa [hx] using hL)
  rw [← volumeAt_mass,physicalRaw_scale hg,mul_right_inj' hp.ne',
    ← sub_eq_zero,cutVolume_return g x L hd hx hL,sub_eq_zero]

theorem lengthRecursion_iff : LengthRecursion ↔
    ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
      ∀ (hx : 0 < x) (hL : ∀ y ∈ L, 0 < y),
      returnAt g x L (by unfold pantsDimension; omega) hx hL = twoCutVolume g x L := by
  constructor
  · intro h a ha y M hm hy hM
    exact (physical_recursion_iff a y M (by unfold pantsDimension; omega) hy hM
      (by omega)).mp (h a ha y M hm hy hM)
  intro h a ha y M hm hy hM
  exact (physical_recursion_iff a y M (by unfold pantsDimension; omega) hy hM
    (by omega)).mpr (h a ha y M hm hy hM)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
