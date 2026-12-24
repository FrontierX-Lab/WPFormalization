import Papers.WP.Proof.Local.BorderedSource.ReferenceCuspCutVertex
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkedOrbit

/-! Read the original cusp or inherited cuff word in one actual component
of the marked cut, using the same equivariant plane marking. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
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

/-- The original peripheral word fixes an actual marked cut component
reached by pushing the corresponding reference end to an arbitrary deep
neighborhood. The same result applies to a zero end and to a positive
boundary word, without identifying their respective geometric models. -/
theorem marked_peripheral_fixes_cut_vertex_in_reference_neighborhood
    {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val k} {L : Fin k → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (W : ℍ ≃ₜ ℍ) (hW : ∀ (d : Deck R.val) (z : ℍ),
      W (d • z) = markedReferenceDeckEquiv ρ d • W z)
    {m : ℕ} (cut : Fin m → PSLAxis (BorderedWP.markedImage ρ)) (j : Fin k)
    (U : Set (FilledPoint l.group)) (hU : IsOpen U) (hCenter : newPoint l.group (peripheralCuspClass R.val l P j) ∈ U)
    (hAvoid : ∀ x : WP.Geometry.HyperbolicModel.OrbitSurface l.group, oldPoint l.group x ∈ U →
      markedOrbitHomeomorph (markedReferenceDeckEquiv ρ) W hW
          (liftHomeomorph R.val l x) ∉ downstairsCut (BorderedWP.markedImage ρ) cut) :
    let Γ := BorderedWP.markedImage ρ
    let e := markedReferenceDeckEquiv ρ
    let H := (liftHomeomorph R.val l).trans (markedOrbitHomeomorph e W hW)
    ∃ z : CutPoint Γ cut,
      oldPoint l.group (H.symm (projection Γ z.val)) ∈ U ∧
      e (P.generator j) ∈ componentStabilizer Γ cut (ConnectedComponents.mk z) := by
  dsimp only
  let Γ := BorderedWP.markedImage ρ
  let e := markedReferenceDeckEquiv ρ
  let H := (liftHomeomorph R.val l).trans (markedOrbitHomeomorph e W hW)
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
  have hProj (t : unitInterval) : projection Γ (W (G t)) = H (g.map t) := by
    have hp : WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (G t) = g.map t := congrFun hG t
    rw [←hp]
    rfl
  have hCut (t : unitInterval) : W (G t) ∈ cutOpen Γ cut := by
    change projection Γ (W (G t)) ∉ downstairsCut Γ cut
    rw [hProj]
    exact hAvoid (g.map t) (hg t)
  let Z (t : unitInterval) : CutPoint Γ cut := ⟨W (G t),hCut t⟩
  have hZ : Continuous Z := (W.continuous.comp G.continuous).subtype_mk hCut
  have he : Z 1 = pointMove Γ cut (e (P.generator j)) (Z 0) := by
    apply Subtype.ext
    have hAct := lift_action R.val l a.val (G 0)
    change (l.equivalence (peripheralLift R.val l P j) : PSL2) • G 0 =
      (a.val : SL(2,ℝ)) • G 0 at hAct
    rw [peripheralLift_project] at hAct
    change W (G 1) = (e (P.generator j) : PSL2) • W (G 0)
    rw [hGEnd,←hAct]
    exact hW (P.generator j) (G 0)
  have hJoined : Joined (Z 0) (Z 1) := ⟨⟨⟨Z,hZ⟩,rfl,rfl⟩⟩
  have hComp : ConnectedComponents.mk (Z 1) = ConnectedComponents.mk (Z 0) :=
    ConnectedComponents.coe_eq_coe'.mpr (pathComponent_subset_component _ hJoined)
  refine ⟨Z 0,?_,component_fixed_of_point _ _ _ _ _ rfl (he ▸ hComp)⟩
  change oldPoint l.group (H.symm (projection Γ (W (G 0)))) ∈ U
  rw [hProj,H.symm_apply_apply]
  exact hg 0

end WP.V5.Local.BorderedSource
