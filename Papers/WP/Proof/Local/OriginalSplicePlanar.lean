import Papers.WP.Proof.Local.OriginalSpliceScale
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedChildPlanarHeightApproximation
import Papers.WP.Proof.Local.MarkedSignedScale

/-! The full angular contour and its retained child have close signed labels at each time. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot StarFactor SelectedChildJoint FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry RootPrefixGeometry

open scoped unitInterval
open OrdinaryOffspring.MarkedSpatialShape
open private strict_rerooted_physical_forest from
  Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedChildPlanarHeightApproximation

set_option maxHeartbeats 1500000 in
-- Preserve the dependent physical rank when rotating the incoming patch.
theorem original_retained_signed_label (N : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N + 1) (p : BlackPort d.1) (C : CompleteDecoration)
    (hRecorded : jointCode (N + 1) d = Sum.inr (C, d.2.2 p))
    (hBig : (N + 1) / 2 < (d.2.2 p).1.numLeaves)
    (i : LeafNodeIndex (d.2.2 p).1) (hCells : ForestCellSupport d)
    (hNoRight : noRightCubicAngles (forestRerootTree d
      (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val))
    (ε : ℝ) (hε : 0 < ε) (hCutoff : ε ≤ Real.pi / 2)
    (hGood : forestRerootTree d
      (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val ∉
        originalContourSmallAngleEvent ε) :
    let T := forestRerootTree d
      (forestChildPhysicalRankEquiv d p (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val
    let U := physicalLeafReroot (d.2.2 p) ((leafNodeOrder (d.2.2 p).1 i).val+1)
    ∀ s : I, |signedValue N T s - signedValue (d.2.2 p).1.numLeaves U s| ≤
      (12 * ((completeSideMass C - 1 : ℕ) : ℝ)) *
        (signedScale N * (2 * (2 * Real.log (Real.pi / (2 * ε))))) := by
  intro T U
  obtain ⟨m,k,hSize,hRoot,hBlack,hSupport,hUp,hRank⟩ :=
    actual_forest_rotate_childPlanarRank_into_upper d p i hCells hNoRight
  let g := (successorFiniteForest^[m]) d
  let P : BlackPort g.1 := ⟨.inl (),hBlack⟩
  have hPort : g.2.2 P = forestUpTree g := (forestSlotTree_black g _ hBlack).symm
  have hBig' : (N + 1) / 2 < (g.2.2 P).1.numLeaves := by rwa [hPort,hUp]
  have hCount : forestLeafCount g = N + 1 := hSize.trans hN
  let D := completeForPort g.1 P g.2
  have hCode : jointCode (N + 1) g = Sum.inr (D,forestUpTree g) := by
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
  have hBound := original_upper_scaled_label_at_child N g hCount D hCode
    k hk hBlack hSupport.1 hSupport.2 (strict_rerooted_physical_forest g k.val hSupport)
    ε hε hCutoff (by rwa [hRoot])
  dsimp only at hBound
  rw [hRoot,hUp,hRank,hSame] at hBound
  have hLen : U.1.numLeaves = (d.2.2 p).1.numLeaves := afterLeafSuccessors_numLeaves _ _
  change ∀ s : I, |signedValue N T s - signedValue U.1.numLeaves U s| ≤ _ at hBound
  rw [hLen] at hBound
  exact hBound

end WP.V5.Brownian.BC.FiniteForestCoding
