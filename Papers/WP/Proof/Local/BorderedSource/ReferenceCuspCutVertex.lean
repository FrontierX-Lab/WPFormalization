import Papers.WP.Proof.Local.BorderedSource.ReferencePeripheralHomotopy
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.CuspLabels.Labels
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

/-! A freely moved original peripheral loop identifies its actual cut
vertex by its exact deck endpoint. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.SubgroupLoops (projectedLoop)
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualCuspCountProof

/-- A neighborhood of the very same original filled cusp label that
avoids the cut contains an actual point of its assigned cut component. -/
theorem actual_cusp_vertex_hits_filled_neighborhood
    {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val k)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {m : ℕ} (cut : Fin m → PSLAxis R.val) (hs : IsSimpleCut R.val cut) (j : Fin k)
    (U : Set (FilledPoint l.group)) (hU : IsOpen U) (hCenter : newPoint l.group (peripheralCuspClass R.val l P j) ∈ U)
    (hAvoid : ∀ x : WP.Geometry.HyperbolicModel.OrbitSurface l.group, oldPoint l.group x ∈ U →
      liftHomeomorph R.val l x ∉ downstairsCut R.val cut) :
    ∃ z : CutPoint R.val cut,
      oldPoint l.group ((liftHomeomorph R.val l).symm (projection R.val z.val)) ∈ U ∧
      ConnectedComponents.mk z = cuspVertex R.val cut P j := by
  let a := peripheralPrimitive R.val l P j
  let w := UpperHalfPlane.I
  let p : Path w ((a.val : SL(2,ℝ)) • w) := PathConnectedSpace.somePath _ _
  let F : C(unitInterval,ℍ) := p.toContinuousMap
  have hEnd : F 1 = (a.val : SL(2,ℝ)) • F 0 := by
    change p 1 = (a.val : SL(2,ℝ)) • p 0
    rw [p.target,p.source]
  let f := projectedLoop l.group F a.val hEnd
  obtain ⟨g,hfg,hg⟩ := freelyHomotopic_in_original_cusp_neighborhood l.group
    f F rfl a.val hEnd a 1 1 (by simp) U hU hCenter
  obtain ⟨G,hG,hGEnd⟩ := exists_lift_of_freelyHomotopic l.group f g hfg F rfl a.val hEnd
  have hProject (t : unitInterval) : WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (G t) = g.map t :=
    congrFun hG t
  have hCut (t : unitInterval) : G t ∈ cutOpen R.val cut := by
    change projection R.val (G t) ∉ downstairsCut R.val cut
    change liftHomeomorph R.val l (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (G t)) ∉ _
    rw [hProject t]
    exact hAvoid (g.map t) (hg t)
  let Z (t : unitInterval) : CutPoint R.val cut := ⟨G t,hCut t⟩
  have hZ : Continuous Z := G.continuous.subtype_mk hCut
  have he : Z 1 = pointMove R.val cut (P.generator j) (Z 0) := by
    apply Subtype.ext
    change G 1 = (P.generator j : PSL2) • G 0
    have hAct := lift_action R.val l a.val (G 0)
    change (l.equivalence (peripheralLift R.val l P j) : PSL2) • G 0 =
      (a.val : SL(2,ℝ)) • G 0 at hAct
    rw [peripheralLift_project] at hAct
    exact hGEnd.trans hAct.symm
  have hJoined : Joined (Z 0) (Z 1) := ⟨⟨⟨Z,hZ⟩,rfl,rfl⟩⟩
  have hComp : ConnectedComponents.mk (Z 1) = ConnectedComponents.mk (Z 0) := by
    apply Quotient.sound
    apply connectedComponent_eq_iff_mem.mpr
    exact pathComponent_subset_component _ hJoined
  let v : Vertex R.val cut := ConnectedComponents.mk (Z 0)
  have hFixed : P.generator j ∈ componentStabilizer R.val cut v :=
    component_fixed_of_point R.val cut (P.generator j) v (Z 0) rfl (he ▸ hComp)
  have hv : cuspVertex R.val cut P j = v :=
    nonaxialVertex_eq_of_fixed R.val cut hs (P.generator j) (P.primitive j)
      (parabolic_not_axial (P.parabolic j)) v hFixed
  refine ⟨Z 0,?_,hv.symm⟩
  change oldPoint l.group ((liftHomeomorph R.val l).symm
    (liftHomeomorph R.val l (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (G 0)))) ∈ U
  rw [Homeomorph.symm_apply_apply,hProject 0]
  exact hg 0

end WP.V5.Local.BorderedSource
