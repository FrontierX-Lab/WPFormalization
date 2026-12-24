import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveAiryTailDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalExteriorJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.CarlemanDominatedKernel

/-! Cauchy cross operators between the positive Airy segment and the two left exterior rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual PainleveKapaevActual

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private lemma positiveTail_exterior_denom_le {a ε ρ s t : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (hs : 0 < s) (ht : 0 < t) :
    a / 2 * (s + t) ≤
      ‖kapaevPositiveAiryTailPoint a ρ s - kapaevAiryScaledLeftRay a ε (ρ + t)‖ := by
  let p := kapaevPositiveAiryTailPoint a ρ s
  let r := kapaevAiryScaledLeftRay a ε (ρ + t)
  have hR := re_kapaevExteriorDisplacement ha hε (add_nonneg hρ.le ht.le)
  change (r + 2 * (a : ℂ)).re = -(a * (ρ + t)) / 2 at hR
  rw [add_re, mul_re, ofReal_re, ofReal_im] at hR
  norm_num at hR
  have hP : p.re = a * (ρ + s) - 2 * a := by simp only [p, kapaevPositiveAiryTailPoint, ofReal_re]
  have hD := re_le_norm (p - r)
  rw [sub_re, hP] at hD
  change _ ≤ ‖p - r‖
  apply le_trans _ hD
  nlinarith only [hR, mul_nonneg ha.le hρ.le, mul_nonneg ha.le hs.le]

/-- The tangent of a left ray seen from a receiving point on the positive line. -/
def kapaevExteriorPositiveTailKernel (a ε ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) /
    (kapaevAiryScaledLeftRay a ε (ρ + p.2) - kapaevPositiveAiryTailPoint a ρ p.1)

/-- The tangent of the positive segment seen from a receiving point on a left ray. -/
def kapaevPositiveTailExteriorKernel (a ε ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (a : ℂ) / (kapaevPositiveAiryTailPoint a ρ p.2 - kapaevAiryScaledLeftRay a ε (ρ + p.1))

private lemma norm_kapaevExteriorPositiveTailKernel_le {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ‖kapaevExteriorPositiveTailKernel a ε ρ (s, t)‖ ≤ 2 / (s + t) := by
  rw [kapaevExteriorPositiveTailKernel, norm_div, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos ha, norm_kapaevAiryLeftRay_tangent hε, mul_one, norm_sub_rev]
  refine (div_le_div_of_nonneg_left ha.le (by positivity)
    (positiveTail_exterior_denom_le ha hε hρ hs ht)).trans_eq ?_
  field_simp [ha.ne', (add_pos hs ht).ne']

private lemma norm_kapaevPositiveTailExteriorKernel_le {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ‖kapaevPositiveTailExteriorKernel a ε ρ (s, t)‖ ≤ 2 / (s + t) := by
  rw [kapaevPositiveTailExteriorKernel, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos ha,
    add_comm s t]
  refine (div_le_div_of_nonneg_left ha.le (by positivity)
    (positiveTail_exterior_denom_le ha hε hρ ht hs)).trans_eq ?_
  field_simp [ha.ne', (add_pos ht hs).ne']

private lemma measurable_kapaevExteriorPositiveTailKernel (a ε ρ : ℝ) :
    Measurable (kapaevExteriorPositiveTailKernel a ε ρ) := by
  unfold kapaevExteriorPositiveTailKernel kapaevPositiveAiryTailPoint kapaevAiryScaledLeftRay
  fun_prop

private lemma measurable_kapaevPositiveTailExteriorKernel (a ε ρ : ℝ) :
    Measurable (kapaevPositiveTailExteriorKernel a ε ρ) := by
  unfold kapaevPositiveTailExteriorKernel kapaevPositiveAiryTailPoint kapaevAiryScaledLeftRay
  fun_prop

/-- The literal left-ray to positive-line Cauchy kernel before finite-segment restriction. -/
def kapaevExteriorPositiveTailOperator {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) : CauchyHalfRayL2 →L[ℂ] CauchyHalfRayL2 :=
  carlemanDominatedKernelCLM (measurable_kapaevExteriorPositiveTailKernel a ε ρ) (by norm_num)
    (norm_kapaevExteriorPositiveTailKernel_le ha hε hρ)

/-- The literal positive-line to left-ray Cauchy kernel used with a zero-extended source. -/
def kapaevPositiveTailExteriorOperator {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) : CauchyHalfRayL2 →L[ℂ] CauchyHalfRayL2 :=
  carlemanDominatedKernelCLM (measurable_kapaevPositiveTailExteriorKernel a ε ρ) (by norm_num)
    (norm_kapaevPositiveTailExteriorKernel_le ha hε hρ)

theorem norm_kapaevExteriorPositiveTailOperator_le {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) :
    ‖kapaevExteriorPositiveTailOperator ha hε hρ‖ ≤ 2 * Real.pi :=
  norm_carlemanDominatedKernelCLM_le _ _ _

theorem norm_kapaevPositiveTailExteriorOperator_le {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) :
    ‖kapaevPositiveTailExteriorOperator ha hε hρ‖ ≤ 2 * Real.pi :=
  norm_carlemanDominatedKernelCLM_le _ _ _

theorem kapaevExteriorPositiveTailOperator_ae {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (f : CauchyHalfRayL2) :
    (kapaevExteriorPositiveTailOperator ha hε hρ f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => ∫ t, kapaevExteriorPositiveTailKernel a ε ρ (s, t) * f t ∂rayMeasure :=
  carlemanDominatedKernelCLM_ae _ _ _ f

theorem kapaevPositiveTailExteriorOperator_ae {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (f : CauchyHalfRayL2) :
    (kapaevPositiveTailExteriorOperator ha hε hρ f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => ∫ t, kapaevPositiveTailExteriorKernel a ε ρ (s, t) * f t ∂rayMeasure :=
  carlemanDominatedKernelCLM_ae _ _ _ f

end WP.Analysis.PainleveKapaevSaddleActual
