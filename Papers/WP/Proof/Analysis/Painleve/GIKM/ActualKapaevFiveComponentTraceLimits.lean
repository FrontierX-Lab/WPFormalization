import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentTraceRows
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailAnalyticAcross
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedExteriorTraceLimit
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCircleTraceLimit

/-! The full analytic reconstruction has the five original boundary traces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory Set PainleveCauchyActual
open scoped Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

theorem exists_subseq_kapaevFiveComponentCauchy_circle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[<] (1 : ℝ))) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      ∀ᵐ θ ∂haarAddCircle,
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (kapaevMatchingCircle a (if upper then a * ρ * w (r n) else a * ρ / w (r n)) θ)) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).1.1.1 θ)) := by
  obtain ⟨r, hr, hOld⟩ := exists_subseq_kapaevMixedPhysicalCauchy_circle_trace h upper f.1 w hw
  refine ⟨r, hr, ?_⟩
  have hNull : ∀ᵐ θ : AddCircle (1 : ℝ) ∂haarAddCircle, θ ≠ 0 := by
    change {θ | θ ≠ 0} ∈ ae haarAddCircle
    rw [mem_ae_iff]
    simpa only [compl_ofPred, not_not, ofPred_eq_eq_singleton] using
      kapaev_matching_circle_angular_singleton_null (0 : AddCircle (1 : ℝ))
  filter_upwards [hOld, hNull, kapaevFiveComponentBoundary_circle_ae h upper f] with θ hh hθ hb
  have hZ := (tendsto_circleNormalPoint_at_one a ρ θ upper).comp
    ((hw.comp hr).mono_right nhdsWithin_le_nhds)
  have hA := kapaevPositiveTailCauchy_analytic h f.2 _
    (kapaevMatchingCircle_notMem_closedPositiveTail h hθ)
  rw [hb]
  exact hh.add (hA.continuousAt.tendsto.comp hZ)

theorem exists_seq_kapaevFiveComponentCauchy_circle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] (1 : ℝ)) ∧
      ∀ᵐ θ ∂haarAddCircle,
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (kapaevMatchingCircle a (if upper then a * ρ * r n else a * ρ / r n) θ)) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).1.1.1 θ)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[<] (1 : ℝ))
  obtain ⟨r, hr, hTrace⟩ := exists_subseq_kapaevFiveComponentCauchy_circle_trace h upper f w hw
  exact ⟨w ∘ r, hw.comp hr, hTrace⟩

theorem exists_subseq_kapaevFiveComponentCauchy_leftPositive_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[>] (0 : ℝ))) :
    ∃ y : ℕ → ℕ, Tendsto y atTop atTop ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (kapaevExteriorNormalPoint a 1 ρ s (w (y n)) upper)) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).1.1.2.1 s)) := by
  obtain ⟨y, hy, hOld⟩ := exists_subseq_kapaevMixedPhysicalCauchy_exteriorPos_trace h upper f.1 w hw
  refine ⟨y, hy, ?_⟩
  filter_upwards [hOld, kapaevFiveComponentBoundary_leftPositive_ae h upper f,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))]
    with s hh hb hs
  have hZ := (tendsto_exteriorNormalPoint_at_zero a 1 ρ s upper).comp
    ((hw.comp hy).mono_right nhdsWithin_le_nhds)
  have hA := kapaevPositiveTailCauchy_analytic h f.2 _
    (kapaevExteriorPoint_notMem_closedPositiveTail h (ε := 1) (by norm_num) (show 0 < s from hs).le)
  rw [hb]
  exact hh.add (hA.continuousAt.tendsto.comp hZ)

theorem exists_seq_kapaevFiveComponentCauchy_leftPositive_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (kapaevExteriorNormalPoint a 1 ρ s (y n) upper)) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).1.1.2.1 s)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨y, hy, hTrace⟩ := exists_subseq_kapaevFiveComponentCauchy_leftPositive_trace h upper f w hw
  exact ⟨w ∘ y, hw.comp hy, hTrace⟩

theorem exists_subseq_kapaevFiveComponentCauchy_leftNegative_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[>] (0 : ℝ))) :
    ∃ y : ℕ → ℕ, Tendsto y atTop atTop ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (kapaevExteriorNormalPoint a (-1) ρ s (w (y n)) upper)) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).1.1.2.2 s)) := by
  obtain ⟨y, hy, hOld⟩ := exists_subseq_kapaevMixedPhysicalCauchy_exteriorNeg_trace h upper f.1 w hw
  refine ⟨y, hy, ?_⟩
  filter_upwards [hOld, kapaevFiveComponentBoundary_leftNegative_ae h upper f,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))]
    with s hh hb hs
  have hZ := (tendsto_exteriorNormalPoint_at_zero a (-1) ρ s upper).comp
    ((hw.comp hy).mono_right nhdsWithin_le_nhds)
  have hA := kapaevPositiveTailCauchy_analytic h f.2 _
    (kapaevExteriorPoint_notMem_closedPositiveTail h (ε := -1) (by norm_num) (show 0 < s from hs).le)
  rw [hb]
  exact hh.add (hA.continuousAt.tendsto.comp hZ)

theorem exists_seq_kapaevFiveComponentCauchy_leftNegative_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (kapaevExteriorNormalPoint a (-1) ρ s (y n) upper)) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).1.1.2.2 s)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨y, hy, hTrace⟩ := exists_subseq_kapaevFiveComponentCauchy_leftNegative_trace h upper f w hw
  exact ⟨w ∘ y, hw.comp hy, hTrace⟩

theorem exists_subseq_kapaevFiveComponentCauchy_saddle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[>] (0 : ℝ))) :
    ∃ y : ℕ → ℕ, Tendsto y atTop atTop ∧
      ∀ᵐ q ∂(volume : Measure ℝ),
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (saddleNormalPoint a q (if upper then w (y n) else -(w (y n))))) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).1.2 q)) := by
  obtain ⟨y, hy, hOld⟩ := exists_subseq_kapaevMixedPhysicalCauchy_saddle_trace h upper f.1 w hw
  refine ⟨y, hy, ?_⟩
  filter_upwards [hOld, kapaevFiveComponentBoundary_saddle_ae h upper f,
    Measure.ae_ne (volume : Measure ℝ) 0] with q hh hb hq
  have hZ := (tendsto_saddleNormalPoint_at_zero a q upper).comp
    ((hw.comp hy).mono_right nhdsWithin_le_nhds)
  have hA := kapaevPositiveTailCauchy_analytic h f.2 _
    (kapaevSaddlePoint_notMem_closedPositiveTail h hq)
  rw [hb]
  exact hh.add (hA.continuousAt.tendsto.comp hZ)

theorem exists_seq_kapaevFiveComponentCauchy_saddle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ q ∂(volume : Measure ℝ),
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (saddleNormalPoint a q (if upper then y n else -y n))) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).1.2 q)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨y, hy, hTrace⟩ := exists_subseq_kapaevFiveComponentCauchy_saddle_trace h upper f w hw
  exact ⟨w ∘ y, hw.comp hy, hTrace⟩

/-- The positive and negative physical normal approaches on the original finite segment. -/
def kapaevPositiveTailNormalPoint (a ρ s y : ℝ) (upper : Bool) : ℂ :=
  kapaevPositiveTailAffinePoint a ρ (if upper then (s : ℂ) + (y : ℂ) * I
    else (s : ℂ) - (y : ℂ) * I)

theorem tendsto_positiveTailNormalPoint_at_zero (a ρ s : ℝ) (upper : Bool) :
    Tendsto (fun y => kapaevPositiveTailNormalPoint a ρ s y upper) (𝓝 (0 : ℝ))
      (𝓝 (kapaevPositiveAiryTailPoint a ρ s)) := by
  have hC : Continuous (fun y => kapaevPositiveTailNormalPoint a ρ s y upper) := by
    unfold kapaevPositiveTailNormalPoint kapaevPositiveTailAffinePoint
    cases upper
    · simp only [Bool.false_eq_true, ite_false]; fun_prop
    · simp only [ite_true]; fun_prop
  have h0 : kapaevPositiveTailNormalPoint a ρ s 0 upper = kapaevPositiveAiryTailPoint a ρ s := by
    unfold kapaevPositiveTailNormalPoint kapaevPositiveTailAffinePoint kapaevPositiveAiryTailPoint
    simp only [ofReal_zero, zero_mul, add_zero, sub_zero, ite_self]
    push_cast
    ring
  simpa only [h0] using hC.continuousAt.tendsto (x := (0 : ℝ))

/-- The entire correction has its original positive-segment trace almost everywhere. -/
theorem exists_subseq_kapaevFiveComponentCauchy_positive_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[>] (0 : ℝ))) :
    ∃ y : ℕ → ℕ, Tendsto y atTop atTop ∧
      ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (kapaevPositiveTailNormalPoint a ρ s (w (y n)) upper)) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).2 s)) := by
  let p := kapaevPositiveTailPhysicalDensity h f.2
  let e := extendRestrictedLine measurableSet_Ioo p
  let F (y : ℝ) := restrictLine (Ioo 0 (3 - ρ))
    (if upper then upperCauchyAtHeight y e else lowerCauchyAtDepth y e)
  let B := if upper then upperRestrictedLineCauchyProjection measurableSet_Ioo p
    else lowerRestrictedLineCauchyProjection measurableSet_Ioo p
  have hF : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    cases upper
    · exact (kapaevPositiveTailCauchy_lower_trace h f.2).1
    · exact (kapaevPositiveTailCauchy_upper_trace h f.2).1
  have hV : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      (F y : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
        fun s => kapaevPositiveTailCauchy a ρ f.2 (kapaevPositiveTailNormalPoint a ρ s y upper) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy₀ : 0 < y := hy
    cases upper
    · exact (kapaevPositiveTailCauchy_lower_trace h f.2).2 hy₀
    · exact (kapaevPositiveTailCauchy_upper_trace h f.2).2 hy₀
  obtain ⟨y, hy, hOwn⟩ := exists_seq_tendsto_trace_of_L2_generic (hF.comp hw) (hw.eventually hV)
  refine ⟨y, hy, ?_⟩
  filter_upwards [hOwn, kapaevFiveComponentBoundary_positive_ae h upper f,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := 3 - ρ))]
    with s hP hb hs
  have hZ := (tendsto_positiveTailNormalPoint_at_zero a ρ s upper).comp
    ((hw.comp hy).mono_right nhdsWithin_le_nhds)
  have hA := kapaevMixedPhysicalCauchy_analytic h f.1 _
    (kapaevPositiveAiryTailPoint_notMem_mixedContour h hs)
  rw [hb, add_comm]
  exact (hA.continuousAt.tendsto.comp hZ).add hP

theorem exists_seq_kapaevFiveComponentCauchy_positive_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
        Tendsto (fun n => kapaevFiveComponentCauchy a ρ f
          (kapaevPositiveTailNormalPoint a ρ s (y n) upper)) atTop
          (𝓝 ((kapaevFiveComponentBoundary h upper f).2 s)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨y, hy, hTrace⟩ := exists_subseq_kapaevFiveComponentCauchy_positive_trace h upper f w hw
  exact ⟨w ∘ y, hw.comp hy, hTrace⟩

end WP.Analysis.PainleveKapaevSaddleActual
