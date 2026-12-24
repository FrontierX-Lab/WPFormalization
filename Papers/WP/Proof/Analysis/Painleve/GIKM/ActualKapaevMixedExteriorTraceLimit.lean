import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedSaddleTraceLimit
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedExteriorBoundary

/-! Almost-everywhere trace limits of the entire analytic correction on both exterior rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual
open scoped Topology

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private def rayDiagonalProjection (upper : Bool) (p : CauchyHalfRayL2) : CauchyHalfRayL2 :=
  if upper then upperHalfRayCauchyProjection p else lowerHalfRayCauchyProjection p

private def rayDiagonalAtOffset (upper : Bool) (p : CauchyHalfRayL2) (y : ℝ) : CauchyHalfRayL2 :=
  let p₀ := extendRestrictedLine measurableSet_Ioi p
  restrictLine (Ioi 0) (if upper then upperCauchyAtHeight y p₀ else lowerCauchyAtDepth y p₀)

/-- The original positive or negative normal offset in the affine exterior-ray coordinate. -/
def kapaevExteriorNormalPoint (a ε ρ s y : ℝ) (upper : Bool) : ℂ :=
  kapaevExteriorAffinePoint a ε ρ (if upper then (s : ℂ) + (y : ℂ) * I
    else (s : ℂ) - (y : ℂ) * I)

lemma tendsto_exteriorNormalPoint_at_zero (a ε ρ s : ℝ) (upper : Bool) :
    Tendsto (fun y => kapaevExteriorNormalPoint a ε ρ s y upper) (𝓝 (0 : ℝ))
      (𝓝 (kapaevAiryScaledLeftRay a ε (ρ + s))) := by
  let Φ := fun y => kapaevExteriorNormalPoint a ε ρ s y upper
  have hCont : Continuous Φ := by
    unfold Φ kapaevExteriorNormalPoint kapaevExteriorAffinePoint
    cases upper
    · simp only [Bool.false_eq_true, ite_false]
      fun_prop
    · simp only [ite_true]
      fun_prop
  have hVal : Φ 0 = kapaevAiryScaledLeftRay a ε (ρ + s) := by
    unfold Φ kapaevExteriorNormalPoint kapaevExteriorAffinePoint kapaevAiryScaledLeftRay
    simp only [ofReal_zero, zero_mul, add_zero, sub_zero, ite_self, ofReal_add]
  simpa only [hVal] using hCont.continuousAt.tendsto (x := 0)

private theorem exists_subseq_mixedExterior_trace {a ε δ ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (hd : δ ^ 2 = 1) (hNe : ε ≠ δ)
    (upper : Bool) (f : KapaevMixedDensity) (p own other b : CauchyHalfRayL2)
    (hV : ∀ᶠ y in 𝓝[>] (0 : ℝ), (rayDiagonalAtOffset upper p y : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => kapaevMixedExteriorCauchy a ε ρ own (kapaevExteriorNormalPoint a ε ρ s y upper))
    (hb : (b : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => (rayDiagonalProjection upper p) s +
        kapaevMixedCircleCauchy a ρ f (kapaevAiryScaledLeftRay a ε (ρ + s)) +
        kapaevMixedExteriorCauchy a δ ρ other (kapaevAiryScaledLeftRay a ε (ρ + s)) +
        kapaevMixedSaddleCauchy a f (kapaevAiryScaledLeftRay a ε (ρ + s)))
    (hSum : ∀ z, kapaevMixedPhysicalCauchy a ρ f z =
      kapaevMixedExteriorCauchy a ε ρ own z + kapaevMixedCircleCauchy a ρ f z +
        kapaevMixedExteriorCauchy a δ ρ other z + kapaevMixedSaddleCauchy a f z)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[>] (0 : ℝ))) :
    ∃ y : ℕ → ℕ, Tendsto y atTop atTop ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (kapaevExteriorNormalPoint a ε ρ s (w (y n)) upper)) atTop (𝓝 (b s)) := by
  let p₀ := extendRestrictedLine measurableSet_Ioi p
  have hF : Tendsto (rayDiagonalAtOffset upper p) (𝓝[>] (0 : ℝ))
      (𝓝 (rayDiagonalProjection upper p)) := by
    cases upper
    · exact (lipschitz_restrictLine (Ioi 0)).continuous.continuousAt.tendsto.comp
        ((lowerCauchyAtDepth_tendsto p₀).mono_left nhdsWithin_le_nhds)
    · exact (lipschitz_restrictLine (Ioi 0)).continuous.continuousAt.tendsto.comp
        ((upperCauchyAtHeight_tendsto p₀).mono_left nhdsWithin_le_nhds)
  obtain ⟨y, hy, hOwn⟩ := exists_seq_tendsto_trace_of_L2_generic (hF.comp hw) (hw.eventually hV)
  refine ⟨y, hy, ?_⟩
  filter_upwards [hOwn, hb, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
    with s hl hB hs
  have hs₀ : 0 < s := hs
  have hNormal := (tendsto_exteriorNormalPoint_at_zero a ε ρ s upper).comp
    ((hw.comp hy).mono_right nhdsWithin_le_nhds)
  obtain ⟨hC, hO, hS⟩ := analyticAt_mixedExteriorCrossTerms h he hd hNe hs₀ f other
  have hLC := hl.add (hC.continuousAt.tendsto.comp hNormal)
  have hLimit := (hLC.add (hO.continuousAt.tendsto.comp hNormal)).add
    (hS.continuousAt.tendsto.comp hNormal)
  rw [hB]
  exact hLimit.congr fun _ => (hSum _).symm

theorem exists_subseq_kapaevMixedPhysicalCauchy_exteriorPos_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedDensity)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[>] (0 : ℝ))) :
    ∃ y : ℕ → ℕ, Tendsto y atTop atTop ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (kapaevExteriorNormalPoint a 1 ρ s (w (y n)) upper)) atTop
          (𝓝 ((kapaevMixedCauchyBoundary h upper f).1.2.1 s)) := by
  let p := (kapaevMixedPhysicalDensity h f).1.2.1
  refine exists_subseq_mixedExterior_trace h (ε := 1) (δ := -1) (by norm_num) (by norm_num)
    (by norm_num) upper f p f.1.2.1 f.1.2.2 (kapaevMixedCauchyBoundary h upper f).1.2.1
    ?_ (kapaevMixedCauchyBoundary_exteriorPos_ae h upper f) ?_ w hw
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy₀ : 0 < y := hy
    cases upper
    · exact (kapaevMixedExteriorCauchy_lower_trace h (ε := 1) (by norm_num) f.1.2.1).2 hy₀
    · exact (kapaevMixedExteriorCauchy_upper_trace h (ε := 1) (by norm_num) f.1.2.1).2 hy₀
  · intro z
    rw [kapaevMixedPhysicalCauchy_eq_traced_sum]
    ring

theorem exists_seq_kapaevMixedPhysicalCauchy_exteriorPos_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedDensity) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (kapaevExteriorNormalPoint a 1 ρ s (y n) upper)) atTop
          (𝓝 ((kapaevMixedCauchyBoundary h upper f).1.2.1 s)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨y, hy, hTrace⟩ := exists_subseq_kapaevMixedPhysicalCauchy_exteriorPos_trace h upper f w hw
  exact ⟨w ∘ y, hw.comp hy, hTrace⟩

theorem exists_subseq_kapaevMixedPhysicalCauchy_exteriorNeg_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedDensity)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[>] (0 : ℝ))) :
    ∃ y : ℕ → ℕ, Tendsto y atTop atTop ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (kapaevExteriorNormalPoint a (-1) ρ s (w (y n)) upper)) atTop
          (𝓝 ((kapaevMixedCauchyBoundary h upper f).1.2.2 s)) := by
  let p := (kapaevMixedPhysicalDensity h f).1.2.2
  refine exists_subseq_mixedExterior_trace h (ε := -1) (δ := 1) (by norm_num) (by norm_num)
    (by norm_num) upper f p f.1.2.2 f.1.2.1 (kapaevMixedCauchyBoundary h upper f).1.2.2
    ?_ (kapaevMixedCauchyBoundary_exteriorNeg_ae h upper f) ?_ w hw
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy₀ : 0 < y := hy
    cases upper
    · exact (kapaevMixedExteriorCauchy_lower_trace h (ε := -1) (by norm_num) f.1.2.2).2 hy₀
    · exact (kapaevMixedExteriorCauchy_upper_trace h (ε := -1) (by norm_num) f.1.2.2).2 hy₀
  · intro z
    rw [kapaevMixedPhysicalCauchy_eq_traced_sum]
    ring

theorem exists_seq_kapaevMixedPhysicalCauchy_exteriorNeg_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedDensity) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ s ∂rayMeasure,
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (kapaevExteriorNormalPoint a (-1) ρ s (y n) upper)) atTop
          (𝓝 ((kapaevMixedCauchyBoundary h upper f).1.2.2 s)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨y, hy, hTrace⟩ := exists_subseq_kapaevMixedPhysicalCauchy_exteriorNeg_trace h upper f w hw
  exact ⟨w ∘ y, hw.comp hy, hTrace⟩

end WP.Analysis.PainleveKapaevSaddleActual
