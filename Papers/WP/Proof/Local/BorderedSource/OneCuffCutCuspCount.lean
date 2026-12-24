import Papers.WP.Proof.Local.BorderedSource.RelativeCutCusps
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! The labels of the mixed marked parent count the geometric cusps of
the actual finite-cut stabilizer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set
open scoped UpperHalfPlane MatrixGroups Topology Pointwise

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.FN
open WP.V5.Local.CosetUnfolding
open WP.V5.ActualCutFibre WP.V5.Stage1 WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps

local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

/-- The cardinality of the physical cusp classes of the literal matrix
cut stabilizer is exactly the number of original labels in its shore. -/
theorem matched_singleton_cusp_count (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSLAxis Γ) (c : Classes.Primitive l.group)
    (hTrace : Classes.trace l.group c = slProjection l.group '' axisSet (a.deck : PSL2))
    (hs : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period))
    {k : ℕ} (P : PeripheralSystem Γ k)
    (y : ℍ) (hy : y ∈ CutTree.cutOpen Γ (fun _ : Fin 1 => a)) :
    Nat.card (ParabolicCuspClass (FiniteCut.pieceGroup l.group {c} y)) =
      cuspCount Γ (fun _ : Fin 1 => a) P (ConnectedComponents.mk ⟨y,hy⟩) := by
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let v : Vertex Γ cut := ConnectedComponents.mk ⟨y,hy⟩
  let F : Finset (Classes.Primitive l.group) := {c}
  let e := liftHomeomorph Γ l
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  have hDown : downstairsCut Γ cut = projection Γ '' axisSet (a.deck : PSL2) := by
    rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    simp only [downstairsCut,cut,pslAxisTrace,iUnion_const]
  have hCut : FiniteCut.cutTrace l.group F = Classes.trace l.group c := by
    ext z
    simp [F,FiniteCut.cutTrace]
  have hOpen : CutTree.cutOpen Γ cut = FiniteCut.cutOpen l.group F := by
    ext z
    have he : e (slProjection l.group z) = projection Γ z := rfl
    change projection Γ z ∉ downstairsCut Γ cut ↔ slProjection l.group z ∉ FiniteCut.cutTrace l.group F
    rw [hDown,hCut,hTrace,←he]
    have him : e '' (slProjection l.group '' axisSet (a.deck : PSL2)) =
        projection Γ '' axisSet (a.deck : PSL2) := by rw [image_image]; rfl
    rw [←him,e.injective.mem_set_image]
  have hRegion : componentRegion Γ cut v = FiniteCut.cutComponent l.group F y := by
    rw [componentRegion_eq_componentIn Γ cut v ⟨y,hy⟩ rfl]
    change connectedComponentIn (CutTree.cutOpen Γ cut) y =
      connectedComponentIn (FiniteCut.cutOpen l.group F) y
    rw [hOpen]
  have hStab : cutStabilizer Γ l F y = componentStabilizer Γ cut v := by
    ext g
    let s := l.equivalence.symm g
    rw [← l.equivalence.apply_symm_apply g,cutStabilizer_mem]
    rw [mem_componentStabilizer_iff_region,hRegion]
    change ((fun z : ℍ => (s : SL(2,ℝ)) • z) '' FiniteCut.cutComponent l.group F y =
      FiniteCut.cutComponent l.group F y) ↔
      (fun z : ℍ => (l.equivalence s : PSL2) • z) '' FiniteCut.cutComponent l.group F y =
        FiniteCut.cutComponent l.group F y
    simp only [CoherentLift.lift_action]
  have hSimple : IsSimpleCut Γ cut :=
    ⟨fun _ => hs,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨Q,_⟩ := exists_component_peripheral Γ cut hSimple P v
  let D := cutSurface Γ l F y
  let m := cutLift Γ l F y
  have hD : D = subgroupSurface Γ (componentStabilizer Γ cut v) := by
    change subgroupSurface Γ (cutStabilizer Γ l F y) = _
    rw [hStab]
  let Q' : PeripheralSystem D (cuspCount Γ cut P v) := hD.symm ▸ Q
  let := CoherentLift.lift_discrete (Deck D) m
  let := CoherentLift.native_free_of_torsionFree (Deck D) D.property.2
  let := CoherentLift.lift_free (Deck D) m
  have hCard := actual_cuspClass_card D m Q'
  change Nat.card (ParabolicCuspClass (FiniteCut.pieceGroup l.group F y)) = cuspCount Γ cut P v
  rwa [cutLift_group Γ l F y] at hCard

end WP.V5.Local.BorderedSource
