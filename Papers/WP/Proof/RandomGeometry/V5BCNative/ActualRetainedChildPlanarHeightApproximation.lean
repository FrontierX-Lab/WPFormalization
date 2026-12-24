import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedUpperContourHeightBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRecordedUpperChildPlanarRotation

/-! At a genuine physical leaf of the recorded large child, the full
angle-zero contour and that same child's rerooted contour are close at
the identical physical unit times. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot StarFactor SelectedChildJoint FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry RootPrefixGeometry

private theorem strict_rerooted_physical_forest (d : FiniteForestSeed) (k : ℕ)
    (h : ForestCellSupport d) :
    StrictAdmissible 0 (forestRerootTree d k).1 (forestRerootTree d k).2 := by
  induction k with
  | zero => exact fullForestTree_strict d h.1 h.2
  | succ k ih => exact (successorCoordinates_free_iff _ _).mpr ih

set_option maxHeartbeats 1500000 in
-- Both contour roots retain the dependent local leaf index of the same child.
/-- The actual same-time height bound with the full original physical
root encoded directly by its planar leaf index in the retained child. -/
theorem actual_retained_child_planar_height_bound (N : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N+1) (p : BlackPort d.1) (C : CompleteDecoration)
    (hRecorded : jointCode (N+1) d = Sum.inr (C,d.2.2 p))
    (hBig : (N+1)/2 < (d.2.2 p).1.numLeaves)
    (i : LeafNodeIndex (d.2.2 p).1) (hCells : ForestCellSupport d)
    (hNoRight : noRightCubicAngles (forestRerootTree d
      (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val)) :
    let T := forestRerootTree d
      (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val
    let U := physicalLeafReroot (d.2.2 p) ((leafNodeOrder (d.2.2 p).1 i).val+1)
    dist (finiteNormalizedContourHeight T) (finiteNormalizedContourHeight U) ≤
      (8 * ((completeSideMass C - 1 : ℕ) : ℝ) + 4) / Real.sqrt ((N : ℝ) + 1) := by
  intro T U
  obtain ⟨m,k,hSize,hRoot,hBlack,hSupport,hUp,hRank⟩ :=
    actual_forest_rotate_childPlanarRank_into_upper d p i hCells hNoRight
  let g := (successorFiniteForest^[m]) d
  let P : BlackPort g.1 := ⟨.inl (),hBlack⟩
  have hPort : g.2.2 P = forestUpTree g := (forestSlotTree_black g _ hBlack).symm
  have hBig' : (N+1)/2 < (g.2.2 P).1.numLeaves := by rwa [hPort,hUp]
  have hCount : forestLeafCount g = N+1 := hSize.trans hN
  let D := completeForPort g.1 P g.2
  have hCode : jointCode (N+1) g = Sum.inr (D,forestUpTree g) := by
    rw [jointCode_of_big _ g hCount P hBig',hPort]
  have hChild := (actual_recorded_child_size _ d hN C (d.2.2 p) hRecorded).1
  have hChild' := (actual_recorded_child_size _ g hCount D (forestUpTree g) hCode).1
  have hSame : completeSideMass D = completeSideMass C := by
    rw [hUp,hChild] at hChild'
    have := (d.2.2 p).1.numLeaves_pos
    omega
  have hk : k.val < (forestUpTree g).1.numLeaves := by
    rw [hRank,hUp]
    exact (leafNodeOrder (d.2.2 p).1 i).isLt
  have hBound := actual_rerooted_upper_child_contour_height_from_child_rank N g hCount D hCode
    k hk hBlack hSupport.1 hSupport.2 (strict_rerooted_physical_forest g k.val hSupport)
  rw [hRoot,hUp,hRank,hSame] at hBound
  exact hBound

end WP.V5.Brownian.BC.FiniteForestCoding
