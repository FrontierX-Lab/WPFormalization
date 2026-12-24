import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualReturningCornerWalk
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualOrientedReturningBoundaryCycles
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLoopReverse

/-! Retain both distinct corner walks of an oriented returning ribbon. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Walk

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Local.WordMinimum
open scoped unitInterval


open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.GeodesicNeighborhood WP.V5.Stage1.LeafNeighborhood


variable {X : Type} [MetricSpace X]
local notation "I₀" => unitInterval
local notation "C₀" => WP.Topology.FiniteCyclicInterval.classics

open _root_.Classical in
theorem paired (U A : ℝ → X) (hU : Continuous U) (hA : Continuous A)
    (L b t : ℝ) (h0 : A 0 = U 0) (ht : A t = U b) (hL : U L = U 0)
    (N : EmbeddedNetwork.{0, 0} X) (D : NeighborhoodData N)
    (M : RecordedThreeEdges N ![0, b, 0] ![b, L, t] ![U, U, A])
    (e : Fin 3 ≃ D.rotation.BoundaryCycle N)
    (he : ∀ j, D.rotation.cycleDarts N (e j) =
      {(M.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (j,false)),
       (M.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (j,true))}) :
    let P := affinePhasePath A hA 0 t
    let Q := (affinePhasePath U hU b 0).cast ht h0
    let R := (affinePhasePath U hU b L).cast ht (h0.trans hL.symm)
    ∃ f g : ClosedLoop X, f.Simple ∧ g.Simple ∧ Disjoint f.trace g.trace ∧
      f.UnorientedFreelyHomotopic (twoArmClosedLoop P Q) ∧
      g.UnorientedFreelyHomotopic (twoArmClosedLoop P R) := by
  classical
  intro P Q R
  let u := (![0, b, 0] : Fin 3 → ℝ)
  let v := (![b, L, t] : Fin 3 → ℝ)
  let k := (![U, U, A] : Fin 3 → ℝ → X)
  have hd (i) (r : I₀) :
      dartPoint N ((M.index i,false),r) = k i (u i+r.val*(v i-u i)) ∧
      dartPoint N ((M.index i,true),r) = k i (v i+r.val*(u i-v i)) := by
    have hk : N.curve (M.index i) = k i := congrFun M.curve_eq i
    have hu : N.start (M.index i) = u i := congrFun M.start_eq i
    have hv : N.finish (M.index i) = v i := congrFun M.finish_eq i
    constructor
    · change N.curve (M.index i) ((1-r.val)*N.start (M.index i)+r.val*N.finish (M.index i)) = _
      rw [hk,hu,hv]
      congr 1
      ring
    · change N.curve (M.index i) ((1-r.val)*N.finish (M.index i)+r.val*N.start (M.index i)) = _
      rw [hk,hu,hv]
      congr 1
      ring
  let F (i : Fin 3) := NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C₀ (e i))
  have hs (i) : (F i).Simple :=
    NeighborhoodData.frontierLoop_simple N D _ (cycleClosedLoop_simple N D.rotation C₀ (e i))
  have hne : e 1 ≠ e 2 := e.injective.ne (by decide)
  refine ⟨F 1,F 2,hs 1,hs 2,NeighborhoodData.frontierLoop_disjoint N D _ _
    (cycleClosedLoop_traces_disjoint N D.rotation C₀ hne),Or.inl ?_,Or.inr ?_⟩
  · have hD : D.rotation.cycleDarts N (e 1) = {(M.index 2,false),(M.index 0,true)} := by
      rw [he]
      exact @Finset.pair_comm _ (Classical.decEq _) _ _
    exact actual_two_named_dart_frontier_freelyHomotopic_two_arms N D (e 1)
      (M.index 2,false) (M.index 0,true)
      (fun h => Bool.false_ne_true (congrArg Prod.snd h)) hD P Q
      (fun r => (hd 2 r).1) (fun r => (hd 0 r).2)
  · rw [two_arm_closed_loop_reverse]
    refine actual_two_named_dart_frontier_freelyHomotopic_two_arms N D (e 2)
      (M.index 1,true) (M.index 2,true)
      (fun h => (by decide : (1 : Fin 3) ≠ 2) (M.index.injective (congrArg Prod.fst h)))
      (he 2) R.symm P.symm ?_ ?_
    · intro r
      rw [(hd 1 r).2]
      change U (L+r.val*(b-L)) = U (b+(1-r.val)*(L-b))
      congr 1
      ring
    intro r
    rw [(hd 2 r).2]
    change A (t+r.val*(0-t)) = A (0+(1-r.val)*(t-0))
    congr 1
    ring

end Trinion.Walk
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
