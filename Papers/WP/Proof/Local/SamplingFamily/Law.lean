import Papers.WP.Proof.Local.SamplingFamily.Dirichlet
import Papers.WP.Proof.Local.TupleIntegral.SamplingLaws

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Local.SamplingFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- The SAME raw configuration read from the fixed area/angle coordinates. -/
theorem measurable_coordinateConfiguration (R : ℝ) :
    Measurable (fun p : SurfaceGroup × (ℍ × ℝ) => framedConfiguration p.1 R (modelFrame p.2)) := by
  change Measurable ((fun q : SurfaceGroup × PSL2 => framedConfiguration q.1 R q.2) ∘
    (fun p : SurfaceGroup × (ℍ × ℝ) => (p.1,modelFrame p.2)))
  exact (measurable_framedConfiguration R).comp
    (measurable_fst.prodMk (continuous_modelFrame.measurable.comp measurable_snd))

theorem measurableSet_coordinateDirichlet :
    MeasurableSet {p : SurfaceGroup × (ℍ × ℝ) | p.2.1 ∈ dirichletDomain p.1} :=
  measurableSet_dirichletRelation.preimage (measurable_fst.prodMk measurable_snd.fst)

/-- Exact existing quotient-frame pushforward, rewritten in its literal
physical area x normalized-angle coordinates. No Haar input is required. -/
theorem surfaceConfigurationLaw_apply (Gamma : CofiniteSurfaceGroup) (R : ℝ)
    (s : Set (Factorial.Configuration PSL2)) (hs : MeasurableSet s) :
    surfaceConfigurationLaw Gamma R s = (area Gamma.val univ)⁻¹ *
      ((volume : Measure ℍ).prod rotationAngleLaw)
        {p : ℍ × ℝ | p.1 ∈ dirichletDomain Gamma.val ∧
          framedConfiguration Gamma.val R (modelFrame p) ∈ s} := by
  let := rotationAngleLaw_isProbability
  have hf := SamplingBorel.measurable_frameConfiguration Gamma.val R
  have hc : Measurable (fun p : ℍ × ℝ => framedConfiguration Gamma.val R (modelFrame p)) := by
    change Measurable ((fun q : SurfaceGroup × (ℍ × ℝ) =>
      framedConfiguration q.1 R (modelFrame q.2)) ∘ (fun p : ℍ × ℝ => (Gamma.val,p)))
    exact (measurable_coordinateConfiguration R).comp (measurable_const.prodMk measurable_id)
  have hq : Measurable (frameProjection Gamma.val ∘ modelFrame) :=
    (continuous_frameProjection Gamma.val).measurable.comp continuous_modelFrame.measurable
  rw [surfaceConfigurationLaw,normalizedFrameMeasure,Measure.map_smul _ hf.aemeasurable,
    Measure.smul_apply,smul_eq_mul,frameMeasure,Measure.map_map hf hq]
  change (area Gamma.val univ)⁻¹ *
      (frameCoordinateMeasure Gamma.val).map
        (fun p => framedConfiguration Gamma.val R (modelFrame p)) s = _
  rw [Measure.map_apply hc hs,frameCoordinateMeasure,Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_apply (hs.preimage hc)]
  congr 1
  congr 1
  ext p
  simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true,mem_ofPred_eq]
  exact and_comm

/-- Full parametric Borel law on the actual cofinite subgroup space, with
fixed SAME physical area/root/angular normalization and exact configuration. -/
theorem measurable_surfaceConfigurationLaw (R : ℝ) :
    Measurable (fun Gamma : CofiniteSurfaceGroup => surfaceConfigurationLaw Gamma R) := by
  let := rotationAngleLaw_isProbability
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have ht : MeasurableSet {p : SurfaceGroup × (ℍ × ℝ) |
      p.2.1 ∈ dirichletDomain p.1 ∧ framedConfiguration p.1 R (modelFrame p.2) ∈ s} :=
    measurableSet_coordinateDirichlet.inter (hs.preimage (measurable_coordinateConfiguration R))
  have hm := Kernel.measurable_kernel_prodMk_left
    (κ := Kernel.const SurfaceGroup ((volume : Measure ℍ).prod rotationAngleLaw)) ht
  simp only [surfaceConfigurationLaw_apply _ R s hs]
  exact (measurable_areaMass.inv.comp measurable_subtype_coe).mul
    (hm.comp measurable_subtype_coe)

end WP.V5.Local.SamplingFamily
