import Papers.WP.Proof.Local.OriginalAngleBudget
import Papers.WP.Proof.Local.OriginalTurnCompact

/-! Simultaneous full-tree and retained-child bounds, with exactly the same selected port. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry OrdinaryOffspring.MarkedSpatialShape
open Common.Followup WPQStarClassCoupling WP.V5.Brownian.TangentCoding Metric

open private strict_rerooted_physical_forest from
  Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedChildPlanarHeightApproximation

def rankTree (d : FiniteForestSeed) (p : BlackPort d.1) (i : LeafNodeIndex (d.2.2 p).1) :=
  forestRerootTree d (forestChildPhysicalRankEquiv d p
    (actualChildPlanarLeafEquiv (d.2.2 p) i)).val.val

def localTurn (t : FiniteTree) (i : LeafNodeIndex t.1) :=
  physicalLeafReroot t ((leafNodeOrder t.1 i).val+1)

def heightCost (N A : ℕ) := (8 * (A : ℝ) + 4) / Real.sqrt ((N : ℝ) + 1)

def spatialCost (N A : ℕ) := (4 + 12 * (A : ℝ)) * jumpCost N

theorem both_costs_small (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, heightCost n A < ε ∧ spatialCost n A < ε := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 hN)
  have hL : Tendsto (fun n => heightCost n A) atTop (𝓝 0) := by
    simpa only [heightCost,div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hS).const_mul (8 * (A : ℝ) + 4)
  have hR := jumpCost_limit.const_mul (4 + 12 * (A : ℝ))
  rw [mul_zero] at hR
  exact (hL.eventually_lt_const hε).and (hR.eventually_lt_const hε)

set_option maxHeartbeats 1200000 in
-- Both estimates are indexed by the same dependent leaf and physical port.
theorem same_port_error (N A : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N + 1) (p : BlackPort d.1) (C : CompleteDecoration)
    (hRecorded : jointCode (N + 1) d = Sum.inr (C, d.2.2 p))
    (hBig : (N + 1) / 2 < (d.2.2 p).1.numLeaves)
    (i : LeafNodeIndex (d.2.2 p).1) (hCells : ForestCellSupport d)
    (hNoRight : noRightCubicAngles (rankTree d p i))
    (hGood : rankTree d p i ∉ originalContourSmallAngleEvent (originalContourAngleCutoff N))
    (hA : completeSideMass C ≤ A) :
    let T := rankTree d p i
    let U := localTurn (d.2.2 p) i
    dist (finiteNormalizedContourHeight T) (finiteNormalizedContourHeight U) ≤ heightCost N A ∧
      ∀ s : I, |signedPath N T s - signedValue (d.2.2 p).1.numLeaves U s| ≤ spatialCost N A := by
  intro T U
  have hT : T.1.numLeaves = N := by
    change (afterLeafSuccessors (fullForestTree d).1 _).numLeaves = N
    rw [afterLeafSuccessors_numLeaves]
    have hS := forestLeafCount_eq_fullForestTree_size d
    omega
  have hn : 0 < N := hT ▸ T.1.numLeaves_pos
  have hle : completeSideMass C - 1 ≤ A := by omega
  constructor
  · refine (actual_retained_child_planar_height_bound N d hN p C hRecorded
      hBig i hCells hNoRight).trans ?_
    unfold heightCost
    gcongr
  intro s
  have h₁ := strict_signed_error N T (strict_rerooted_physical_forest d _ hCells) hT hGood s
  have h₂ := original_retained_signed_label N d hN p C hRecorded hBig i hCells hNoRight _
    (originalContourAngleCutoff_pos N) (cutoff_bound N hn) hGood s
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change 4 * jumpCost N + (12 * ((completeSideMass C - 1 : ℕ) : ℝ)) * jumpCost N ≤ _
  rw [spatialCost,← add_mul]
  exact mul_le_mul_of_nonneg_right (by gcongr) (jumpCost_nonneg N hn)

end WP.V5.Brownian.BC.FiniteForestCoding
