import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedSaddleTraceLimit
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCircleBoundary

/-! Almost-everywhere trace limits of the entire analytic correction at the original circle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Filter MeasureTheory Set PainleveCauchyActual
open scoped Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private lemma ae_kapaevCircle_away_from_exterior_junction {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∀ᵐ θ : AddCircle (1 : ℝ) ∂haarAddCircle,
      kapaevAiryLeftHalfDirection ε ^ 2 ≠ fourier 1 θ := by
  let j := kapaevExteriorJunctionAngle hε
  have hNull : ∀ᵐ θ ∂haarAddCircle, θ ≠ j := by
    change {θ | θ ≠ j} ∈ ae haarAddCircle
    rw [mem_ae_iff]
    simpa only [compl_ofPred, not_not, ofPred_eq_eq_singleton] using
      kapaev_matching_circle_angular_singleton_null j
  have hJ := (exists_kapaev_airyleft_matching_circle_angular_junction hε).choose_spec.1
  change fourier 1 j = _ at hJ
  let H := AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num : (1 : ℝ) ≠ 0)
  filter_upwards [hNull] with θ hθ he
  apply hθ
  apply H.injective
  apply Subtype.ext
  simpa only [H, AddCircle.homeomorphCircle_apply, ← fourier_one] using he.symm.trans hJ.symm

lemma tendsto_circleNormalPoint_at_one (a ρ : ℝ) (θ : AddCircle (1 : ℝ)) (upper : Bool) :
    Tendsto (fun r => kapaevMatchingCircle a (if upper then a * ρ * r else a * ρ / r) θ)
      (𝓝 (1 : ℝ)) (𝓝 (kapaevMatchingCircle a (a * ρ) θ)) := by
  have hR : ContinuousAt (fun r : ℝ => if upper then a * ρ * r else a * ρ / r) 1 := by
    cases upper
    · exact continuousAt_const.div continuousAt_id one_ne_zero
    · exact continuousAt_const.mul continuousAt_id
  have hVal : (if upper then a * ρ * 1 else a * ρ / 1) = a * ρ := by simp
  have ht : Continuous (fun R : ℝ => kapaevMatchingCircle a R θ) := by
    unfold kapaevMatchingCircle circleCauchyPoint
    fun_prop
  simpa only [Function.comp_def, hVal] using ht.continuousAt.tendsto.comp hR.tendsto

/-- Along a sequence of radial approaches the analytic mixed correction
has its original upper or lower trace on almost every circle point. -/
theorem exists_subseq_kapaevMixedPhysicalCauchy_circle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedDensity)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝[<] (1 : ℝ))) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      ∀ᵐ θ ∂haarAddCircle,
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (kapaevMatchingCircle a (if upper then a * ρ * w (r n) else a * ρ / w (r n)) θ)) atTop
          (𝓝 ((kapaevMixedCauchyBoundary h upper f).1.1 θ)) := by
  let F (r : ℝ) := if upper then insideCircleCauchyAtRadius r f.1.1
    else outsideCircleCauchyAtInverseRadius r f.1.1
  let B := if upper then insideCircleCauchyProjection f.1.1 else outsideCircleCauchyProjection f.1.1
  have hF : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 B) := by
    cases upper
    · exact (kapaevMixedCircleCauchy_outside_trace h f).1
    · exact (kapaevMixedCircleCauchy_inside_trace h f).1
  have hPositive : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
    (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ)) (eventually_gt_nhds zero_lt_one)
  have hV : ∀ᶠ r in 𝓝[<] (1 : ℝ), (F r : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun θ => kapaevMixedCircleCauchy a ρ f
        (kapaevMatchingCircle a (if upper then a * ρ * r else a * ρ / r) θ) := by
    filter_upwards [self_mem_nhdsWithin, hPositive] with r hSmall hPos
    have hlt : r < 1 := hSmall
    cases upper
    · exact (kapaevMixedCircleCauchy_outside_trace h f).2 hPos hlt
    · exact (kapaevMixedCircleCauchy_inside_trace h f).2 hPos.le hlt
  obtain ⟨r, hr, hC⟩ := exists_seq_tendsto_trace_of_L2_generic (hF.comp hw) (hw.eventually hV)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hC, kapaevMixedCauchyBoundary_circle_ae h upper f,
    ae_kapaevCircle_away_from_exterior_junction (ε := 1) (by norm_num),
    ae_kapaevCircle_away_from_exterior_junction (ε := -1) (by norm_num)] with θ hc hb hPos hNeg
  have hNormal := (tendsto_circleNormalPoint_at_one a ρ θ upper).comp
    ((hw.comp hr).mono_right nhdsWithin_le_nhds)
  obtain ⟨hP, hN, hS⟩ := analyticAt_mixedCircleCrossTerms h f θ hPos hNeg
  have hCP := hc.add (hP.continuousAt.tendsto.comp hNormal)
  have hlim := (hCP.add (hN.continuousAt.tendsto.comp hNormal)).add
    (hS.continuousAt.tendsto.comp hNormal)
  change ((kapaevMixedCauchyBoundary h upper f).1.1 θ) =
    B θ + kapaevMixedExteriorCauchy a 1 ρ f.1.2.1 (kapaevMatchingCircle a (a * ρ) θ) +
      kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2 (kapaevMatchingCircle a (a * ρ) θ) +
      kapaevMixedSaddleCauchy a f (kapaevMatchingCircle a (a * ρ) θ) at hb
  rw [hb]
  exact hlim.congr fun _ => (kapaevMixedPhysicalCauchy_eq_traced_sum a ρ f _).symm

theorem exists_seq_kapaevMixedPhysicalCauchy_circle_trace {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (upper : Bool) (f : KapaevMixedDensity) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] (1 : ℝ)) ∧
      ∀ᵐ θ ∂haarAddCircle,
        Tendsto (fun n => kapaevMixedPhysicalCauchy a ρ f
          (kapaevMatchingCircle a (if upper then a * ρ * r n else a * ρ / r n) θ)) atTop
          (𝓝 ((kapaevMixedCauchyBoundary h upper f).1.1 θ)) := by
  obtain ⟨w, hw⟩ := exists_seq_tendsto (𝓝[<] (1 : ℝ))
  obtain ⟨r, hr, hTrace⟩ := exists_subseq_kapaevMixedPhysicalCauchy_circle_trace h upper f w hw
  exact ⟨w ∘ r, hw.comp hr, hTrace⟩

end WP.Analysis.PainleveKapaevSaddleActual
