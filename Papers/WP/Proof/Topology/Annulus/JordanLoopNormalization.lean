import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Papers.WP.Proof.Topology.PlanarJordan
import Papers.WP.Proof.Topology.PlanarDiskHomeomorph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open Set Metric
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.SimpleLoopPrimitive

abbrev PuncturedPlane := {z : ℂ // z ≠ 0}
abbrev UnitSphere := sphere (0:ℂ) 1
abbrev UnitDisk := closedBall (0:ℂ) 1

def planeSphereMap (f : ClosedLoop PuncturedPlane) : C(UnitSphere,ℂ) :=
  ⟨fun z => (sphereMap f z).val,continuous_subtype_val.comp (sphereMap f).continuous⟩

theorem exists_jordan_extension (f : ClosedLoop PuncturedPlane) (hf : f.Simple) :
    ∃ E : ℂ ≃ₜ ℂ, ∀ z : UnitSphere, E z.val = planeSphereMap f z := by
  apply WP.Topology.PlanarJordan.extend_circle
  exact Subtype.val_injective.comp (sphereMap_injective f hf)

lemma extension_on_loop (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) (t : unitInterval) :
    E (WP.Topology.PlanarJordanBridge.circleParam t.val).val = (f.map t).val := by
  rw [hE]
  exact congrArg Subtype.val (sphereMap_circleParam f t)

lemma puncture_not_on_sphere (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) : ‖E.symm 0‖ ≠ 1 := by
  intro hn
  let z : UnitSphere := ⟨E.symm 0,by simpa only [mem_sphere,dist_zero_right] using hn⟩
  have he : planeSphereMap f z = 0 := by rw [← hE];exact E.apply_symm_apply 0
  exact (sphereMap f z).property he

def diskCircleLoop : ClosedLoop UnitDisk where
  map := {
    toFun t := ⟨(WP.Topology.PlanarJordanBridge.circleParam t.val).val,
      sphere_subset_closedBall (WP.Topology.PlanarJordanBridge.circleParam t.val).property⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp
        (WP.Topology.PlanarJordanBridge.continuous_circleParam.comp continuous_subtype_val) }
  closed := by
    apply Subtype.ext
    change (WP.Topology.PlanarJordanBridge.circleParam 0).val =
      (WP.Topology.PlanarJordanBridge.circleParam 1).val
    exact congrArg (fun z : UnitSphere => z.val) WP.Topology.PlanarJordanBridge.circleParam_closes

def diskMap (E : ℂ ≃ₜ ℂ) (houtside : 1 < ‖E.symm 0‖) : C(UnitDisk,PuncturedPlane) where
  toFun z := ⟨E z.val,by
    intro he
    have hz : z.val = E.symm 0 := E.injective (he.trans (E.apply_symm_apply 0).symm)
    have hz' : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using z.property
    rw [hz] at hz'
    exact (not_lt_of_ge hz') houtside⟩
  continuous_toFun := (E.continuous.comp continuous_subtype_val).subtype_mk _

/-- If the puncture is outside the actual Jordan disk, the original loop
bounds a genuine continuous disk in the punctured plane and is based-null. -/
theorem basedClass_eq_one_of_puncture_outside (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) (houtside : 1 < ‖E.symm 0‖) :
    basedClass f = 1 := by
  letI : ContractibleSpace UnitDisk :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,by simp⟩
  have he : mapLoop (diskMap E houtside) diskCircleLoop = f := by
    apply mapLoop_eq_of_pointwise
    intro t
    apply Subtype.ext
    change E (WP.Topology.PlanarJordanBridge.circleParam t.val).val = (f.map t).val
    exact extension_on_loop f E hE t
  have hnull : basedClass (mapLoop (diskMap E houtside) diskCircleLoop) = 1 := by
    rw [← basedClass_map]
    have hd : basedClass diskCircleLoop = 1 := Subsingleton.elim _ _
    rw [hd,map_one]
    rfl
  exact he ▸ hnull

/-- Nontriviality in the actual based fundamental group forces the puncture
inside the Jordan disk. This is proved from a filling, not assumed as winding data. -/
theorem puncture_inside_of_essential (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) (hessential : basedClass f ≠ 1) :
    ‖E.symm 0‖ < 1 := by
  by_contra hn
  have hneq := puncture_not_on_sphere f E hE
  have houtside : 1 < ‖E.symm 0‖ := lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hneq)
  exact hessential (basedClass_eq_one_of_puncture_outside f E hE houtside)

end WP.Topology.SimpleLoopPrimitive
