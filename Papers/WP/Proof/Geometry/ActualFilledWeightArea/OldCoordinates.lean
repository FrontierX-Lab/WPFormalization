import Papers.WP.Proof.Geometry.ActualFilledWeightArea.UpperPlane
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Atlas
import Papers.WP.Proof.Geometry.ActualModifiedArea.Measure

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightArea
open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

lemma old_chart_source_localInverse (p : OrbitSurface Γ) :
    (chartAt ℂ p).source = (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)).source := by
  ext q
  change (q ∈ (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)).source ∧ _) ↔ _
  exact and_iff_left (by exact mem_chart_source ℂ ((OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)) q))

lemma old_chart_target_upper_image (p : OrbitSurface Γ) :
    (chartAt ℂ p).target = UpperHalfPlane.coe ''
      (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)).target := by
  rw [←(chartAt ℂ p).image_source_eq_target,old_chart_source_localInverse]
  change (UpperHalfPlane.coe ∘ (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p))) ''
    (OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)).source = _
  let l := OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨l q,l.map_source hq,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨l.symm u,l.map_target hu,?_⟩
    change (l (l.symm u) : ℂ) = (u:ℂ)
    rw [l.right_inv hu]

/-- The actual unweighted old-chart area law, using the original covering
piece injection and original H2 area. No chart measure law is assumed. -/
theorem original_old_chart_measurePreserving (p : OrbitSurface Γ) :
    MeasurePreserving (fun z : ℂ => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z))
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).restrict (chartAt ℂ p).target)
      ((OrbitSurface.area Γ).restrict (chartAt ℂ p).source) := by
  let l := OrbitSurface.localInverse Γ (OrbitSurface.representative Γ p)
  let U := l.target
  let Q := (chartAt ℂ p).source
  let S := (chartAt ℂ p).target
  let f : ℂ → OrbitSurface Γ := fun z => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)
  have hf : Measurable f := (OrbitSurface.measurable_projection Γ).comp original_ofComplex_measurable
  have hU : MeasurableSet U := l.open_target.measurableSet
  have hQ : MeasurableSet Q := (chartAt ℂ p).open_source.measurableSet
  have hS : MeasurableSet S := (chartAt ℂ p).open_target.measurableSet
  have hinj : InjOn (OrbitSurface.projection Γ) U := by
    intro x hx y hy he
    apply l.symm.injOn hx hy
    simpa only [l,OrbitSurface.localInverse_symm] using he
  have hprojU : OrbitSurface.projection Γ '' U = Q := by
    have h := l.symm.image_source_eq_target
    change OrbitSurface.projection Γ '' l.target = (chartAt ℂ p).source
    rw [old_chart_source_localInverse]
    simpa only [l,OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.symm_target,
      OrbitSurface.localInverse_symm,old_chart_source_localInverse] using h
  have hcoeU : UpperHalfPlane.coe '' U = S := (old_chart_target_upper_image Γ p).symm
  refine ⟨hf,?_⟩
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hf ht,Measure.restrict_apply (hf ht),withDensity_apply _ ((hf ht).inter hS),
    Measure.restrict_apply ht]
  have hpiece : MeasurableSet (OrbitSurface.projection Γ ⁻¹' t ∩ U) :=
    ((OrbitSurface.measurable_projection Γ) ht).inter hU
  have hi : OrbitSurface.projection Γ '' (OrbitSurface.projection Γ ⁻¹' t ∩ U) = t ∩ Q := by
    rw [←hprojU]
    ext q
    constructor
    · rintro ⟨x,⟨hx,hu⟩,rfl⟩
      exact ⟨hx,⟨x,hu,rfl⟩⟩
    · rintro ⟨hq,x,hu,rfl⟩
      exact ⟨x,⟨hq,hu⟩,rfl⟩
  have hcomplex : UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' t ∩ U) = f ⁻¹' t ∩ S := by
    rw [←hcoeU]
    ext z
    constructor
    · rintro ⟨x,⟨hx,hu⟩,rfl⟩
      refine ⟨?_,⟨x,hu,rfl⟩⟩
      simpa only [Set.mem_preimage,f,UpperHalfPlane.ofComplex_apply] using hx
    · rintro ⟨hz,x,hx,rfl⟩
      refine ⟨x,⟨?_,hx⟩,rfl⟩
      simpa only [Set.mem_preimage,f,UpperHalfPlane.ofComplex_apply] using hz
  have harea := OrbitSurface.area_image Γ hpiece (hinj.mono inter_subset_right)
  rw [hi,UpperHalfPlane.volume_eq_lintegral,hcomplex] at harea
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal] at harea
  exact harea.symm
end WP.V5.Spectral.FilledWeightArea
