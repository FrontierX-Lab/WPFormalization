import Papers.WP.Proof.Topology.Annulus.JordanLoopNormalization
import Papers.WP.Proof.Topology.Annulus.CirclePrimitive

noncomputable section
set_option maxHeartbeats 0
open Set Metric
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.SimpleLoopPrimitive

lemma sphere_ne_zero (z : UnitSphere) : z.val ≠ 0 := by
  have hn : ‖z.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using z.property
  exact norm_ne_zero_iff.mp (by rw [hn];norm_num)

def sphereInclusion : C(UnitSphere,PuncturedPlane) :=
  ⟨fun z => ⟨z.val,sphere_ne_zero z⟩,continuous_subtype_val.subtype_mk _⟩

/-- The genuine continuous radial projection on the entire punctured plane. -/
def radialProjection : C(PuncturedPlane,UnitSphere) where
  toFun z := ⟨‖z.val‖⁻¹ • z.val,by
    have hz : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.mpr z.property
    simp only [mem_sphere,dist_zero_right,norm_smul]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hz]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp continuous_subtype_val).inv₀
      (fun z => norm_ne_zero_iff.mpr z.property)).smul continuous_subtype_val

@[simp] lemma radialProjection_sphere (z : UnitSphere) : radialProjection (sphereInclusion z) = z := by
  have hn : ‖z.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using z.property
  apply Subtype.ext
  change ‖z.val‖⁻¹ • z.val = z.val
  simp [hn]

def normalizedPlane (E : ℂ ≃ₜ ℂ) (hq : ‖E.symm 0‖ < 1) : ℂ ≃ₜ ℂ :=
  E.symm.trans (WP.Topology.MovePuncture.movePuncture (E.symm 0) hq)

@[simp] lemma normalizedPlane_zero (E : ℂ ≃ₜ ℂ) (hq : ‖E.symm 0‖ < 1) :
    normalizedPlane E hq 0 = 0 := by
  change WP.Topology.MovePuncture.movePuncture (E.symm 0) hq (E.symm 0) = 0
  exact WP.Topology.MovePuncture.movePuncture_self (E.symm 0) hq

def normalizedPuncture (E : ℂ ≃ₜ ℂ) (hq : ‖E.symm 0‖ < 1) : C(PuncturedPlane,PuncturedPlane) where
  toFun z := ⟨normalizedPlane E hq z.val,fun he =>
    z.property ((normalizedPlane E hq).injective (he.trans (normalizedPlane_zero E hq).symm))⟩
  continuous_toFun := ((normalizedPlane E hq).continuous.comp continuous_subtype_val).subtype_mk _

lemma normalizedPuncture_on_loop (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) (hq : ‖E.symm 0‖ < 1)
    (t : unitInterval) : normalizedPuncture E hq (f.map t) = sphereInclusion
      (WP.Topology.MovePuncture.sphereHomeomorph (E.symm 0) hq
        (WP.Topology.PlanarJordanBridge.circleParam t.val)) := by
  apply Subtype.ext
  change WP.Topology.MovePuncture.movePuncture (E.symm 0) hq (E.symm (f.map t).val) =
    WP.Topology.MovePuncture.movePuncture (E.symm 0) hq
      (WP.Topology.PlanarJordanBridge.circleParam t.val).val
  rw [← extension_on_loop f E hE t,E.symm_apply_apply]

/-- A concrete continuous detector built from the actual ambient Schönflies
extension and the proved interior puncture. Its restriction to the original
parametrized curve is exactly the standard once-around additive-circle loop. -/
def loopDetector (E : ℂ ≃ₜ ℂ) (hq : ‖E.symm 0‖ < 1) : C(PuncturedPlane,UnitAddCircle) :=
  (⟨(AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm,
      (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm.continuous⟩ : C(UnitSphere,UnitAddCircle)).comp
    ((⟨(WP.Topology.MovePuncture.sphereHomeomorph (E.symm 0) hq).symm,
      (WP.Topology.MovePuncture.sphereHomeomorph (E.symm 0) hq).symm.continuous⟩ : C(UnitSphere,UnitSphere)).comp
      (radialProjection.comp (normalizedPuncture E hq)))

lemma loopDetector_on_loop (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) (hq : ‖E.symm 0‖ < 1)
    (t : unitInterval) : loopDetector E hq (f.map t) = standardAddLoop.map t := by
  change (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm
    ((WP.Topology.MovePuncture.sphereHomeomorph (E.symm 0) hq).symm
      (radialProjection (normalizedPuncture E hq (f.map t)))) = (t.val : UnitAddCircle)
  rw [normalizedPuncture_on_loop f E hE hq t,radialProjection_sphere,Homeomorph.symm_apply_apply]
  have he := AddCircle.homeomorphCircle_apply (T := (1:ℝ)) one_ne_zero (t.val : UnitAddCircle)
  change (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm
    (AddCircle.toCircle (t.val : UnitAddCircle)) = _
  rw [← he,Homeomorph.symm_apply_apply]

end WP.Topology.SimpleLoopPrimitive
