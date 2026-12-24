import Papers.WP.Proof.Local.SamplingFamily.PrimitiveConfiguration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace WP.V5.Local.SamplingFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial

def readAt (h a : PSL2) : PSL2 := h⁻¹*a*h

theorem primitive_read_iff (Gamma : SurfaceGroup) (h a : PSL2) :
    IsPrimitiveIn (frameDeck Gamma h) (readAt h a) ↔ IsPrimitiveIn Gamma.val.group a := by
  change IsPrimitiveIn (Gamma.val.group.comap (MulAut.conj h).toMonoidHom) (readAt h a) ↔ _
  have hp := RootWindow.primitive_comap_equiv Gamma.val.group (MulAut.conj h) (readAt h a)
  simpa [readAt,MulAut.conj_apply,mul_assoc] using hp

theorem rawFrame_counting_eval (Gamma : SurfaceGroup) (R : ℝ) (h : PSL2)
    (s : Set PSL2) (hs : MeasurableSet s) :
    (framedConfiguration Gamma R h).countingMeasure s =
      subgroupCounting Gamma.val {a | IsPrimitiveIn Gamma.val.group a ∧
        readAt h a ∈ window R ∧ readAt h a ∈ s} := by
  let T : Set PSL2 := s ∩ primitiveWindow (frameDeck Gamma h) R
  have hTfin : T.Finite := (BallBorel.finite_primitiveWindow (frameDeck Gamma h) R).subset inter_subset_right
  have hT : MeasurableSet T := hTfin.measurableSet
  let e : PSL2 ≃* PSL2 := MulAut.conj h⁻¹
  have hread (a : PSL2) : e a = readAt h a := by simp [e,readAt]
  have hset : {a | IsPrimitiveIn Gamma.val.group a ∧ readAt h a ∈ window R ∧ readAt h a ∈ s} =
      e ⁻¹' T := by
    ext a
    simp only [mem_ofPred_eq,mem_preimage,T,mem_inter_iff,primitiveWindow]
    rw [hread,primitive_read_iff]
    exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩
  have hB : MeasurableSet (e ⁻¹' T) :=
    hT.preimage (IsTopologicalGroup.continuous_conj h⁻¹).measurable
  have hsub : e ⁻¹' T ⊆ (Gamma.val.group : Set PSL2) := by
    intro a ha
    rw [← hset] at ha
    exact ha.1.1
  change (primitiveConfigurationExact (reframedSurface Gamma h) R).countingMeasure s = _
  rw [primitiveConfigurationExact_countingMeasure,primitiveCountingMeasure,
    Measure.restrict_apply hs,hset,subgroupCounting,Measure.restrict_apply hB,
    inter_eq_left.mpr hsub,Measure.count_apply hB]
  change Measure.count T = ((e ⁻¹' T).encard : ℝ≥0∞)
  rw [Measure.count_apply hT,Set.encard_preimage_of_bijective e.bijective]

/-- Joint Borel dependence on actual group and raw oriented PSL frame.
This is stronger than fixed-group frame measurability, and assumes no
parametric configuration-law field. -/
theorem measurable_framedConfiguration (R : ℝ) :
    Measurable (fun p : SurfaceGroup × PSL2 => framedConfiguration p.1 R p.2) := by
  apply measurable_comap_iff.mpr
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hr : Measurable (fun q : (SurfaceGroup × PSL2) × PSL2 => readAt q.1.2 q.2) := by
    unfold readAt
    fun_prop
  have hw : MeasurableSet (window R) :=
    (isClosed_le continuous_displacement continuous_const).measurableSet
  have ht : MeasurableSet {q : (SurfaceGroup × PSL2) × PSL2 |
      IsPrimitiveIn q.1.1.val.group q.2 ∧ readAt q.1.2 q.2 ∈ window R ∧ readAt q.1.2 q.2 ∈ s} :=
    (measurableSet_primitiveRelation.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
      ((hw.preimage hr).inter (hs.preimage hr))
  have hm := Kernel.measurable_kernel_prodMk_left
    (κ := subgroupCountingKernel.comap Prod.fst measurable_fst) ht
  change Measurable (fun p : SurfaceGroup × PSL2 => (framedConfiguration p.1 R p.2).countingMeasure s)
  simp only [rawFrame_counting_eval _ R _ s hs]
  exact hm

end WP.V5.Local.SamplingFamily
