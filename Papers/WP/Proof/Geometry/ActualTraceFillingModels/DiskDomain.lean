import Papers.WP.Proof.Critical.PantsClusterJordan
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! Explicit full plane cover by the closed unit disk and its radial
exterior. The centre and every endpoint are retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.TraceModels
open Set WP.Critical.PantsCluster WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry

abbrev Ray := Ici (0 : ℝ)
abbrev Exterior := {z : ℂ | 1 ≤ ‖z‖}

def unitValue (t : LoopCircle) : ℂ := (loopCircleHomeomorphSphere t).val

lemma unitValue_norm (t : LoopCircle) : ‖unitValue t‖ = 1 := by
  simpa only [unitValue,Metric.mem_sphere,dist_zero_right] using (loopCircleHomeomorphSphere t).property

def diskBoundary : C(LoopCircle,ClosedDisk) where
  toFun t := ⟨unitValue t,by change dist (unitValue t) 0 ≤ 1;rw [dist_zero_right,unitValue_norm]⟩
  continuous_toFun := by
    unfold unitValue
    fun_prop

lemma diskBoundary_injective : Function.Injective diskBoundary := by
  intro a b h
  apply loopCircleHomeomorphSphere.injective
  have hv := congrArg (fun z : ClosedDisk => z.val) h
  exact Subtype.ext hv

lemma diskBoundary_range : Set.range diskBoundary = {z : ClosedDisk | dist z.val 0 = 1} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    change dist (unitValue t) 0 = 1
    rw [dist_zero_right,unitValue_norm]
  · intro hz
    obtain ⟨t,ht⟩ := loopCircleHomeomorphSphere.surjective ⟨z.val,hz⟩
    have hv := congrArg (fun z : Metric.sphere (0 : ℂ) 1 => z.val) ht
    exact ⟨t,Subtype.ext hv⟩

def radialValue (p : LoopCircle × Ray) : ℂ := (1+p.2.val) • unitValue p.1

lemma radialValue_norm (p : LoopCircle × Ray) : ‖radialValue p‖ = 1+p.2.val := by
  have hp : 0 ≤ p.2.val := p.2.property
  rw [radialValue,norm_smul,Real.norm_eq_abs,unitValue_norm,mul_one,abs_of_nonneg]
  linarith

lemma radialValue_zero (t : LoopCircle) : radialValue (t,⟨0,by simp⟩) = unitValue t := by
  simp only [radialValue,add_zero,one_smul]

lemma radialValue_continuous : Continuous radialValue := by
  unfold radialValue unitValue
  fun_prop

lemma exterior_norm_pos (z : Exterior) : 0 < ‖z.val‖ := by
  have hz : 1 ≤ ‖z.val‖ := z.property
  linarith

def normalizedSphere (z : Exterior) : Metric.sphere (0 : ℂ) 1 :=
  ⟨‖z.val‖⁻¹ • z.val,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (exterior_norm_pos z)),inv_mul_cancel₀ (ne_of_gt (exterior_norm_pos z))]⟩

lemma normalizedSphere_continuous : Continuous normalizedSphere := by
  apply Continuous.subtype_mk
  exact ((continuous_norm.comp continuous_subtype_val).inv₀
    (fun z => ne_of_gt (exterior_norm_pos z))).smul continuous_subtype_val

/-- The actual full radial exterior, with infinite ray coordinate norm−1. -/
def exteriorHomeomorph : (LoopCircle × Ray) ≃ₜ Exterior where
  toFun p := ⟨radialValue p,by
    change 1 ≤ ‖radialValue p‖
    rw [radialValue_norm]
    have hp : 0 ≤ p.2.val := p.2.property
    linarith⟩
  invFun z := (loopCircleHomeomorphSphere.symm (normalizedSphere z),
    ⟨‖z.val‖-1,by
      change 0 ≤ ‖z.val‖-1
      have hz : 1 ≤ ‖z.val‖ := z.property
      linarith⟩)
  left_inv p := by
    have hp : 0 ≤ p.2.val := p.2.property
    apply Prod.ext
    · apply loopCircleHomeomorphSphere.injective
      rw [Homeomorph.apply_symm_apply]
      apply Subtype.ext
      change ‖radialValue p‖⁻¹ • radialValue p = unitValue p.1
      rw [radialValue_norm,radialValue,smul_smul,inv_mul_cancel₀ (by linarith),one_smul]
    · apply Subtype.ext
      change ‖radialValue p‖-1=p.2.val
      rw [radialValue_norm]
      ring
  right_inv z := by
    apply Subtype.ext
    change (1+(‖z.val‖-1)) • (loopCircleHomeomorphSphere
      (loopCircleHomeomorphSphere.symm (normalizedSphere z))).val = z.val
    rw [Homeomorph.apply_symm_apply]
    change (1+(‖z.val‖-1)) • (‖z.val‖⁻¹ • z.val) = z.val
    rw [show 1+(‖z.val‖-1)=‖z.val‖ by ring,smul_smul,
      mul_inv_cancel₀ (ne_of_gt (exterior_norm_pos z)),one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact radialValue_continuous
  continuous_invFun := by
    apply Continuous.prodMk
    · exact loopCircleHomeomorphSphere.symm.continuous.comp normalizedSphere_continuous
    · apply Continuous.subtype_mk
      exact (continuous_norm.comp continuous_subtype_val).sub continuous_const

lemma radialValue_isClosedEmbedding : _root_.Topology.IsClosedEmbedding radialValue :=
  (isClosed_le continuous_const continuous_norm).isClosedEmbedding_subtypeVal.comp exteriorHomeomorph.isClosedEmbedding

lemma radialValue_range : Set.range radialValue = {z : ℂ | 1 ≤ ‖z‖} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact (exteriorHomeomorph p).property
  · intro hz
    exact ⟨exteriorHomeomorph.symm ⟨z,hz⟩,
      congrArg Subtype.val (exteriorHomeomorph.apply_symm_apply ⟨z,hz⟩)⟩

end WP.V5.Stage1.TraceModels
