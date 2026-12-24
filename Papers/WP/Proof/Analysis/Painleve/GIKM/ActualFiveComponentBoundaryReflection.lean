import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualFiveComponentContourReflection

/-! The analytically reflected correction has the exact original traces on all five pieces. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory PainleveCauchyActual Set
open scoped ComplexConjugate Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

theorem saddleNormalPoint_conj (a q y : ℝ) :
    saddleNormalPoint a (-q) y = conj (saddleNormalPoint a q y) := by
  simp only [saddleNormalPoint, saddleContour_conj, saddleContourDeriv_conj, map_add,
    map_mul, conj_ofReal, conj_I, mul_neg, neg_mul, neg_neg]

theorem kapaevExteriorNormalPoint_conj (a ε ρ r y : ℝ) (upper : Bool) :
    kapaevExteriorNormalPoint a (-ε) ρ r y (!upper) =
      conj (kapaevExteriorNormalPoint a ε ρ r y upper) := by
  cases upper <;> simp [kapaevExteriorNormalPoint, kapaevExteriorAffinePoint,
    kapaevAiryLeftHalfDirection_conj, map_ofNat] <;> ring_nf <;> simp

theorem kapaevPositiveTailNormalPoint_conj (a ρ r y : ℝ) (upper : Bool) :
    kapaevPositiveTailNormalPoint a ρ r y (!upper) =
      conj (kapaevPositiveTailNormalPoint a ρ r y upper) := by
  cases upper <;> simp [kapaevPositiveTailNormalPoint, kapaevPositiveTailAffinePoint, map_ofNat] <;> ring_nf <;> simp

private theorem reflected_trace_unique {u v : ℕ → ℂ} {x y : ℂ}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (he : ∀ n, u n = conj (v n)) : x = conj y := by
  exact tendsto_nhds_unique hu ((Complex.continuous_conj.continuousAt.tendsto.comp hv).congr
    fun n => (he n).symm)

theorem kapaevFiveComponentBoundary_reflect_circle {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentBoundary h upper (kapaevFiveComponentReflectedDensity f)).1.1.1
      =ᵐ[angularMeasure] fun θ => conj ((kapaevFiveComponentBoundary h upper f).1.1.1 (-θ)) := by
  let g := kapaevFiveComponentReflectedDensity f
  obtain ⟨r, hr, hg⟩ := exists_seq_kapaevFiveComponentCauchy_circle_trace h upper g
  obtain ⟨j, hj, hf⟩ := exists_subseq_kapaevFiveComponentCauchy_circle_trace h upper f r hr
  have hReindex := (Measure.measurePreserving_neg angularMeasure).quasiMeasurePreserving.ae hf
  filter_upwards [hg, hReindex] with θ hgθ hfθ
  apply reflected_trace_unique (hgθ.comp hj) hfθ
  intro n
  dsimp only [Function.comp_apply, g]
  rw [kapaevFiveComponentCauchy_reflect h f, ← kapaevMatchingCircle_conj]

theorem kapaevFiveComponentBoundary_reflect_saddle {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentBoundary h upper (kapaevFiveComponentReflectedDensity f)).1.2
      =ᵐ[volume] fun q => conj ((kapaevFiveComponentBoundary h upper f).1.2 (-q)) := by
  let g := kapaevFiveComponentReflectedDensity f
  obtain ⟨r, hr, hg⟩ := exists_seq_kapaevFiveComponentCauchy_saddle_trace h upper g
  obtain ⟨j, hj, hf⟩ := exists_subseq_kapaevFiveComponentCauchy_saddle_trace h upper f r hr
  have hReindex := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hf
  filter_upwards [hg, hReindex] with q hgq hfq
  apply reflected_trace_unique (hgq.comp hj) hfq
  intro n
  dsimp only [Function.comp_apply, g]
  rw [kapaevFiveComponentCauchy_reflect h f, ← saddleNormalPoint_conj]

theorem kapaevFiveComponentBoundary_reflect_leftPositive {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentBoundary h upper (kapaevFiveComponentReflectedDensity f)).1.1.2.1
      =ᵐ[rayMeasure] fun r => conj ((kapaevFiveComponentBoundary h (!upper) f).1.1.2.2 r) := by
  let g := kapaevFiveComponentReflectedDensity f
  obtain ⟨r, hr, hg⟩ := exists_seq_kapaevFiveComponentCauchy_leftPositive_trace h upper g
  obtain ⟨j, hj, hf⟩ := exists_subseq_kapaevFiveComponentCauchy_leftNegative_trace h (!upper) f r hr
  filter_upwards [hg, hf] with q hgq hfq
  apply reflected_trace_unique (hgq.comp hj) hfq
  intro n
  dsimp only [Function.comp_apply, g]
  rw [kapaevFiveComponentCauchy_reflect h f, ← kapaevExteriorNormalPoint_conj a 1]

theorem kapaevFiveComponentBoundary_reflect_leftNegative {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentBoundary h upper (kapaevFiveComponentReflectedDensity f)).1.1.2.2
      =ᵐ[rayMeasure] fun r => conj ((kapaevFiveComponentBoundary h (!upper) f).1.1.2.1 r) := by
  let g := kapaevFiveComponentReflectedDensity f
  obtain ⟨r, hr, hg⟩ := exists_seq_kapaevFiveComponentCauchy_leftNegative_trace h upper g
  obtain ⟨j, hj, hf⟩ := exists_subseq_kapaevFiveComponentCauchy_leftPositive_trace h (!upper) f r hr
  filter_upwards [hg, hf] with q hgq hfq
  apply reflected_trace_unique (hgq.comp hj) hfq
  intro n
  dsimp only [Function.comp_apply, g]
  rw [kapaevFiveComponentCauchy_reflect h f, ← kapaevExteriorNormalPoint_conj a (-1)] <;> norm_num

theorem kapaevFiveComponentBoundary_reflect_positive {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentBoundary h upper (kapaevFiveComponentReflectedDensity f)).2
      =ᵐ[kapaevPositiveAiryTailMeasure ρ] fun r => conj ((kapaevFiveComponentBoundary h (!upper) f).2 r) := by
  let g := kapaevFiveComponentReflectedDensity f
  obtain ⟨r, hr, hg⟩ := exists_seq_kapaevFiveComponentCauchy_positive_trace h upper g
  obtain ⟨j, hj, hf⟩ := exists_subseq_kapaevFiveComponentCauchy_positive_trace h (!upper) f r hr
  filter_upwards [hg, hf] with q hgq hfq
  apply reflected_trace_unique (hgq.comp hj) hfq
  intro n
  dsimp only [Function.comp_apply, g]
  rw [kapaevFiveComponentCauchy_reflect h f, ← kapaevPositiveTailNormalPoint_conj]

end WP.Analysis.PainleveKapaevSaddleActual
