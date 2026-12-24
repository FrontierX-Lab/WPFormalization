import Papers.WP.Proof.Local.SurfaceRooting.SurfaceBorel
import Papers.WP.Proof.Local.SamplingFamily.Law

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Local.SurfaceRooting
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.SamplingFamily

/-- Sample the SAME actual Dirichlet area and uniform angle, and retain the
entire actual surface subgroup read in that frame. This is not a configuration law. -/
def surfaceFrameLaw (Gamma : CofiniteSurfaceGroup) : Measure SurfaceGroup :=
  (area Gamma.val univ)⁻¹ • (frameCoordinateMeasure Gamma.val).map
    (fun p : ℍ × ℝ => reframedSurface Gamma.val (modelFrame p))

theorem measurable_fixed_coordinateSurface (Gamma : SurfaceGroup) :
    Measurable (fun p : ℍ × ℝ => reframedSurface Gamma (modelFrame p)) :=
  Measurable.of_uncurry_left
    (f := fun G : SurfaceGroup => fun p : ℍ × ℝ => reframedSurface G (modelFrame p))
    measurable_coordinateSurface (x := Gamma)

/-- Literal physical-area formula. No independent root law or pair source
is supplied, and the original area normalization is unchanged. -/
theorem surfaceFrameLaw_apply (Gamma : CofiniteSurfaceGroup)
    (s : Set SurfaceGroup) (hs : MeasurableSet s) :
    surfaceFrameLaw Gamma s=(area Gamma.val univ)⁻¹ *
      ((volume : Measure ℍ).prod rotationAngleLaw)
        {p : ℍ × ℝ | p.1 ∈ dirichletDomain Gamma.val ∧
          reframedSurface Gamma.val (modelFrame p) ∈ s} := by
  let := rotationAngleLaw_isProbability
  have hc := measurable_fixed_coordinateSurface Gamma.val
  rw [surfaceFrameLaw,Measure.smul_apply,smul_eq_mul,Measure.map_apply hc hs,
    frameCoordinateMeasure,Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_apply (hs.preimage hc)]
  congr 1
  congr 1
  ext p
  simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true,mem_ofPred_eq]
  exact and_comm

/-- Full measure-valued Borel family on the existing cofinite subgroup
subtype; no family-masquerading source field is used. -/
theorem measurable_surfaceFrameLaw : Measurable surfaceFrameLaw := by
  let := rotationAngleLaw_isProbability
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have ht : MeasurableSet {p : SurfaceGroup × (ℍ × ℝ) |
      p.2.1 ∈ dirichletDomain p.1 ∧ reframedSurface p.1 (modelFrame p.2) ∈ s} :=
    measurableSet_coordinateDirichlet.inter (hs.preimage measurable_coordinateSurface)
  have hm := Kernel.measurable_kernel_prodMk_left
    (κ := Kernel.const SurfaceGroup ((volume : Measure ℍ).prod rotationAngleLaw)) ht
  simp only [surfaceFrameLaw_apply _ s hs]
  exact (measurable_areaMass.inv.comp measurable_subtype_coe).mul
    (hm.comp measurable_subtype_coe)

instance surfaceFrameLaw_isProbability (Gamma : CofiniteSurfaceGroup) :
    IsProbabilityMeasure (surfaceFrameLaw Gamma) := by
  constructor
  rw [surfaceFrameLaw,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_fixed_coordinateSurface Gamma.val) MeasurableSet.univ,preimage_univ]
  have hc : frameCoordinateMeasure Gamma.val univ=area Gamma.val univ := by
    rw [←frameMeasure_univ,frameMeasure,
      Measure.map_apply ((continuous_frameProjection Gamma.val).comp continuous_modelFrame).measurable
        MeasurableSet.univ,preimage_univ]
  rw [hc]
  exact ENNReal.inv_mul_cancel Gamma.property.1 Gamma.property.2

/-- Forgetting only the existing subtype proof recovers the ORIGINAL
rootedFrameLaw, not the unrooted original groupLaw. -/
theorem surfaceFrameLaw_map_val (Gamma : CofiniteSurfaceGroup) :
    (surfaceFrameLaw Gamma).map (fun G : SurfaceGroup => G.val)=rootedFrameLaw Gamma := by
  rw [surfaceFrameLaw,Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_map measurable_subtype_coe (measurable_fixed_coordinateSurface Gamma.val)]
  rfl

end WP.V5.Local.SurfaceRooting
