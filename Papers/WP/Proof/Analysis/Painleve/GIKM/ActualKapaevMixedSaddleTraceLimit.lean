import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCrossAnalytic
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedSaddleBoundary
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Almost-everywhere trace limits of the entire analytic correction at the original saddle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual
open scoped Topology

/-- Strong square-integrable convergence gives an almost-everywhere
convergent sequence of the actual pointwise representatives. -/
theorem exists_seq_tendsto_trace_of_L2_generic {T : Type*} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : Filter T} [L.NeBot] [L.IsCountablyGenerated]
    {F : T → Lp ℂ 2 μ} {B : Lp ℂ 2 μ} {V : T → X → ℂ}
    (hF : Tendsto F L (𝓝 B)) (hV : ∀ᶠ y in L, (F y : X → ℂ) =ᵐ[μ] V y) :
    ∃ y : ℕ → T, Tendsto y atTop L ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => V (y n) x) atTop (𝓝 (B x)) := by
  obtain ⟨y, hy, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hy.eventually hV)
  have hAll : ∀ᵐ x ∂μ, ∀ n : ℕ, N ≤ n → F (y n) x = V (y n) x := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ hx _ => hx
    · exact .of_forall fun _ h => (hn h).elim
  refine ⟨y, hy, ?_⟩
  filter_upwards [hAE, hAll] with x hx hxAll
  exact hx.congr' ((eventually_ge_atTop N).mono fun _ h => hxAll _ h)

theorem exists_seq_tendsto_trace_of_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : Filter ℝ} [L.NeBot] [L.IsCountablyGenerated]
    {F : ℝ → Lp ℂ 2 μ} {B : Lp ℂ 2 μ} {V : ℝ → X → ℂ}
    (hF : Tendsto F L (𝓝 B)) (hV : ∀ᶠ y in L, (F y : X → ℂ) =ᵐ[μ] V y) :
    ∃ y : ℕ → ℝ, Tendsto y atTop L ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => V (y n) x) atTop (𝓝 (B x)) := exists_seq_tendsto_trace_of_L2_generic hF hV

lemma tendsto_saddleNormalPoint_at_zero (a q : ℝ) (upper : Bool) :
    Tendsto (fun y => saddleNormalPoint a q (if upper then y else -y))
      (𝓝 (0 : ℝ)) (𝓝 (saddleContour a q)) := by
  have hO : ContinuousAt (fun z : ℝ => (z : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt
  have hY : Tendsto (fun y : ℝ => ((if upper then y else -y : ℝ) : ℂ))
      (𝓝 0) (𝓝 0) := by
    have hZero : ((0 : ℝ) : ℂ) = 0 := ofReal_zero
    have hO' : Tendsto (fun z : ℝ => (z : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa only [hZero] using hO.tendsto
    cases upper
    · have hNeg : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) := by
        have hn : ContinuousAt (fun z : ℝ => -z) 0 := continuous_neg.continuousAt
        simpa only [neg_zero] using hn.tendsto
      simpa only [Bool.false_eq_true, ite_false, Function.comp_def] using hO'.comp hNeg
    · exact hO'
  simpa only [saddleNormalPoint, zero_mul, add_zero] using
    ((hY.mul_const I).mul_const (saddleContourDeriv a q)).const_add (saddleContour a q)

/-- Along a sequence of the original positive or negative saddle normals,
the entire physical correction has the corresponding original mixed trace. -/
theorem exists_subseq_kapaevMixedPhysicalCauchy_saddle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedDensity)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[>] (0 : ℝ))) :
    ∃ y : ℕ → ℕ, Tendsto y atTop atTop ∧
      ∀ᵐ x ∂(volume : Measure ℝ),
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (saddleNormalPoint a x (if upper then w (y n) else -(w (y n))))) atTop
          (𝓝 ((kapaevMixedCauchyBoundary h upper f).2 x)) := by
  let p := (kapaevMixedPhysicalDensity h f).2
  let F (y : ℝ) := if upper then upperSaddleCauchyAtHeight h.positiveScale p y
    else lowerSaddleCauchyAtDepth h.positiveScale p y
  let B := if upper then upperSaddleCauchyBoundary h.positiveScale p
    else lowerSaddleCauchyBoundary h.positiveScale p
  have hF : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    cases upper
    · exact (kapaevMixedSaddleCauchy_lower_trace h f).1
    · exact (kapaevMixedSaddleCauchy_upper_trace h f).1
  have hSmall : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ≤ 1 / 2000000 :=
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2000000))
  have hV : ∀ᶠ y in 𝓝[>] (0 : ℝ), (F y : ℝ → ℂ) =ᵐ[volume]
      fun x => kapaevMixedSaddleCauchy a f (saddleNormalPoint a x (if upper then y else -y)) := by
    filter_upwards [self_mem_nhdsWithin, hSmall] with y hy hy'
    have hy₀ : 0 < y := hy
    cases upper
    · exact (kapaevMixedSaddleCauchy_lower_trace h f).2 hy₀ hy'
    · exact (kapaevMixedSaddleCauchy_upper_trace h f).2 hy₀ hy'
  obtain ⟨y, hy, hS⟩ := exists_seq_tendsto_trace_of_L2_generic (hF.comp hw) (hw.eventually hV)
  refine ⟨y, hy, ?_⟩
  filter_upwards [hS, kapaevMixedCauchyBoundary_saddle_ae h upper f] with x hs hb
  have hNormal := (tendsto_saddleNormalPoint_at_zero a x upper).comp
    ((hw.comp hy).mono_right nhdsWithin_le_nhds)
  obtain ⟨hC, hP, hN⟩ := analyticAt_mixedSaddleCrossTerms h f x
  have hCP := (hC.continuousAt.tendsto.comp hNormal).add (hP.continuousAt.tendsto.comp hNormal)
  have hlim := (hCP.add (hN.continuousAt.tendsto.comp hNormal)).add hs
  change ((kapaevMixedCauchyBoundary h upper f).2 x) =
    B x + kapaevMixedCircleCauchy a ρ f (saddleContour a x) +
      kapaevMixedExteriorCauchy a 1 ρ f.1.2.1 (saddleContour a x) +
      kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2 (saddleContour a x) at hb
  have hValue : ((kapaevMixedCauchyBoundary h upper f).2 x) =
      kapaevMixedCircleCauchy a ρ f (saddleContour a x) +
        kapaevMixedExteriorCauchy a 1 ρ f.1.2.1 (saddleContour a x) +
        kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2 (saddleContour a x) + B x := by
    rw [hb]
    ring
  rw [hValue]
  exact hlim.congr fun n => (kapaevMixedPhysicalCauchy_eq_traced_sum a ρ f _).symm

theorem exists_seq_kapaevMixedPhysicalCauchy_saddle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedDensity) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ x ∂(volume : Measure ℝ),
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (saddleNormalPoint a x (if upper then y n else -y n))) atTop
          (𝓝 ((kapaevMixedCauchyBoundary h upper f).2 x)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨y, hy, hTrace⟩ := exists_subseq_kapaevMixedPhysicalCauchy_saddle_trace h upper f w hw
  exact ⟨w ∘ y, hw.comp hy, hTrace⟩

end WP.Analysis.PainleveKapaevSaddleActual
