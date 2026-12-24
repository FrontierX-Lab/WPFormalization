import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.Charts

noncomputable section
open Set Complex Topology Filter IsManifold
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

@[simp] theorem oldPartial_symm_oldPoint (p : OrbitSurface Γ) :
    (oldInclusionPartial Γ).symm (oldPoint Γ p) = p := by
  have h := (oldInclusionPartial Γ).left_inv (show p ∈ (oldInclusionPartial Γ).source by simp)
  simpa only [oldInclusionPartial_apply] using h

@[simp] theorem centerPartial_symm_centerChart (c : ParabolicCuspClass Γ) (v : FillDisk) :
    (centerInclusionPartial Γ c).symm (centerChart Γ c v) = v := by
  have h := (centerInclusionPartial Γ c).left_inv
    (show v ∈ (centerInclusionPartial Γ c).source by simp)
  simpa only [centerInclusionPartial_apply] using h

@[simp] theorem oldFilledChart_oldPoint (p x : OrbitSurface Γ) :
    oldFilledChart Γ p (oldPoint Γ x) = chartAt ℂ p x := by
  change chartAt ℂ p ((oldInclusionPartial Γ).symm (oldPoint Γ x)) = _
  rw [oldPartial_symm_oldPoint]

@[simp] theorem oldFilledChart_symm_apply (p : OrbitSurface Γ) (z : ℂ) :
    (oldFilledChart Γ p).symm z = oldPoint Γ ((chartAt ℂ p).symm z) := rfl

@[simp] theorem oldFilledChart_target (p : OrbitSurface Γ) :
    (oldFilledChart Γ p).target = (chartAt ℂ p).target := by
  simp only [oldFilledChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, oldInclusionPartial_source,
    preimage_univ, inter_univ]

theorem oldPoint_mem_oldChart_source (p x : OrbitSurface Γ) :
    oldPoint Γ x ∈ (oldFilledChart Γ p).source ↔ x ∈ (chartAt ℂ p).source := by
  change (oldPoint Γ x ∈ (oldInclusionPartial Γ).target ∧
    (oldInclusionPartial Γ).symm (oldPoint Γ x) ∈ (chartAt ℂ p).source) ↔ _
  rw [oldPartial_symm_oldPoint]
  exact and_iff_right ⟨x, Set.mem_univ x, rfl⟩

@[simp] theorem centerFilledChart_on_disk (c : ParabolicCuspClass Γ) (v : FillDisk) :
    centerFilledChart Γ c (centerChart Γ c v) = v.val := by
  change diskInclusionPartial ((centerInclusionPartial Γ c).symm (centerChart Γ c v)) = _
  rw [centerPartial_symm_centerChart, diskInclusionPartial_apply]

@[simp] theorem centerFilledChart_target (c : ParabolicCuspClass Γ) :
    (centerFilledChart Γ c).target = {z : ℂ | ‖z‖ < fillRadius} := by
  simp only [centerFilledChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, centerInclusionPartial_source,
    preimage_univ, inter_univ, diskInclusionPartial_target]

theorem centerFilledChart_symm_apply (c : ParabolicCuspClass Γ) (z : ℂ) (hz : ‖z‖ < fillRadius) :
    (centerFilledChart Γ c).symm z = centerChart Γ c ⟨z, hz⟩ := by
  have h := (centerFilledChart Γ c).left_inv
    (show centerChart Γ c ⟨z, hz⟩ ∈ (centerFilledChart Γ c).source by
      rw [centerFilledChart_source]; exact ⟨_, rfl⟩)
  simpa only [centerFilledChart_on_disk] using h

@[simp] theorem centerFilledChart_oldF (c : ParabolicCuspClass Γ) (w : PuncturedDisk fillRadius) :
    centerFilledChart Γ c (oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c w)) = w.val := by
  rw [← centerChart_puncture Γ c w]
  exact centerFilledChart_on_disk Γ c (punctureInclusion w)

theorem oldPoint_mem_center_source_iff (c : ParabolicCuspClass Γ) (p : OrbitSurface Γ) :
    oldPoint Γ p ∈ (centerFilledChart Γ c).source ↔
      p ∈ Set.range (classDiskMap Γ fillCut fillCut_pos c) := by
  rw [centerFilledChart_source]
  rw [← Set.image_univ]
  change p ∈ oldPoint Γ ⁻¹' (centerChart Γ c '' Set.univ) ↔ _
  rw [oldPoint_preimage_center_image]
  simp only [preimage_univ, image_univ]

/-- The real inverse center-coordinate on ORIGINAL Q is holomorphic at every
nonzero point. The ordinary topology is already fixed, and SAME F/g germs
from the actual cusp are transported through its actual open embedding. -/
theorem center_coordinate_analytic (c : ParabolicCuspClass Γ) (w : PuncturedDisk fillRadius) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun p : OrbitSurface Γ => centerFilledChart Γ c (oldPoint Γ p))
      (classDiskMap Γ fillCut fillCut_pos c w) := by
  obtain ⟨f, g, _hfa, hga, hgerm⟩ := cuspDiskInclusion_bianalytic_germs Γ
    (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) fillCut fillCut_pos w
  apply hga.congr_of_eventuallyEq
  change (fun p : OrbitSurface Γ => centerFilledChart Γ c (oldPoint Γ p)) =ᶠ[𝓝 (classDiskMap Γ fillCut fillCut_pos c w)] g
  rw [← (classDiskMap_isOpenEmbedding Γ fillCut fillCut_pos fillCut_small c).map_nhds_eq w]
  apply Filter.eventually_map.mpr
  have hpull := (continuous_subtype_val : Continuous (fun v : PuncturedDisk fillRadius => v.val)).continuousAt.eventually hgerm
  filter_upwards [hpull] with v hv
  rw [centerFilledChart_oldF]
  exact (hv v.property).2.symm

/-- The actual inverse center-chart, when read back in original Q, is
holomorphic at every nonzero parameter. -/
theorem center_inverse_to_old_analytic (c : ParabolicCuspClass Γ) (w : PuncturedDisk fillRadius) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun z : ℂ => (oldInclusionPartial Γ).symm ((centerFilledChart Γ c).symm z)) w.val := by
  obtain ⟨f, _g, hfa, _hga, hgerm⟩ := cuspDiskInclusion_bianalytic_germs Γ
    (cuspClassPrimitive Γ c).val (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) fillCut fillCut_pos w
  apply hfa.congr_of_eventuallyEq
  have ho : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < fillRadius} :=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hgerm, ho.mem_nhds w.property] with z hz hzp
  rw [centerFilledChart_symm_apply Γ c z hzp.2]
  have hpoint : centerChart Γ c ⟨z, hzp.2⟩ =
      oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c ⟨z, hzp⟩) :=
    centerChart_puncture Γ c ⟨z, hzp⟩
  rw [hpoint, oldPartial_symm_oldPoint]
  exact (hz hzp).1.symm

theorem old_coordinate_analytic (p x : OrbitSurface Γ) (hx : x ∈ (chartAt ℂ p).source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun y : OrbitSurface Γ => oldFilledChart Γ p (oldPoint Γ y)) x := by
  have he : (fun y : OrbitSurface Γ => oldFilledChart Γ p (oldPoint Γ y)) = chartAt ℂ p := by
    funext y
    exact oldFilledChart_oldPoint Γ p y
  rw [he]
  exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hx

theorem old_inverse_to_old_analytic (p : OrbitSurface Γ) (z : ℂ)
    (hz : z ∈ (chartAt ℂ p).target) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun v : ℂ => (oldInclusionPartial Γ).symm ((oldFilledChart Γ p).symm v)) z := by
  have he : (fun v : ℂ => (oldInclusionPartial Γ).symm ((oldFilledChart Γ p).symm v)) =
      (chartAt ℂ p).symm := by
    funext v
    rw [oldFilledChart_symm_apply, oldPartial_symm_oldPoint]
  rw [he]
  exact contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hz

end WP.V5.Local.ConformalWitness.FilledComplex
