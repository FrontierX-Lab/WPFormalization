import Papers.WP.Proof.Local.SamplingFamily.Configuration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
namespace WP.V5.Local.SamplingFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial

/-- The literal primitive configuration is Borel as the actual subgroup
varies. This retains the original finite-configuration evaluation sigma. -/
theorem measurable_primitiveConfigurationExact (R : ℝ) :
    Measurable (fun Gamma : SurfaceGroup => primitiveConfigurationExact Gamma R) := by
  apply measurable_comap_iff.mpr
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hw : MeasurableSet (window R) :=
    (isClosed_le continuous_displacement continuous_const).measurableSet
  have ht : MeasurableSet {p : SurfaceGroup × PSL2 |
      p.2 ∈ s ∧ IsPrimitiveIn p.1.val.group p.2 ∧ p.2 ∈ window R} :=
    (hs.preimage measurable_snd).inter (measurableSet_primitiveRelation.inter (hw.preimage measurable_snd))
  have hm := Kernel.measurable_kernel_prodMk_left (κ := subgroupCountingKernel) ht
  have he : (fun Gamma : SurfaceGroup => (primitiveConfigurationExact Gamma R).countingMeasure s) =
      (fun Gamma => subgroupCountingKernel Gamma (Prod.mk Gamma ⁻¹'
        {p : SurfaceGroup × PSL2 | p.2 ∈ s ∧ IsPrimitiveIn p.1.val.group p.2 ∧ p.2 ∈ window R})) := by
    funext Gamma
    have hb := ht.preimage (measurable_prodMk_left (x := Gamma))
    rw [primitiveConfigurationExact_countingMeasure,primitiveCountingMeasure,
      Measure.restrict_apply hs,subgroupCountingKernel_apply,subgroupCounting,
      Measure.restrict_apply hb]
    congr 1
    ext a
    simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,primitiveWindow]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2⟩,h.2.1.1⟩,fun h => ⟨h.1.1,h.1.2.1,h.1.2.2⟩⟩
  change Measurable (fun Gamma : SurfaceGroup => (primitiveConfigurationExact Gamma R).countingMeasure s)
  rw [he]
  exact hm

end WP.V5.Local.SamplingFamily
