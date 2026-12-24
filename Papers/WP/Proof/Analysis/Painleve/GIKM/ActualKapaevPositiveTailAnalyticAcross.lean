import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentAnalyticCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalExteriorJump

/-! The added finite segment is disjoint from the interiors of the original curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory Set PainleveCauchyActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private lemma positiveTail_shift_re (a ρ s : ℝ) :
    (kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ)).re = a * (ρ + s) := by
  rw [kapaevPositiveAiryTailPoint_eq, sub_add_cancel, ofReal_re]

private lemma positiveTail_shift_norm {a ρ s : ℝ} (ha : 0 < a) (hr : 0 ≤ ρ + s) :
    ‖kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ)‖ = a * (ρ + s) := by
  rw [kapaevPositiveAiryTailPoint_eq, sub_add_cancel, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ha.le hr)]

private lemma matchingCircle_shift {a ρ : ℝ} (θ : AddCircle (1 : ℝ)) :
    kapaevMatchingCircle a (a * ρ) θ + 2 * (a : ℂ) =
      kapaevMatchingCircleDisplacement (a * ρ) θ := by
  unfold kapaevMatchingCircle circleCauchyPoint kapaevMatchingCircleDisplacement
  ring

/-- Each receiving point inside the positive segment lies off the original four closed pieces. -/
theorem kapaevPositiveAiryTailPoint_notMem_mixedContour {a ρ s : ℝ}
    (h : KapaevMixedContourScale a ρ) (hs : s ∈ Ioo 0 (3 - ρ)) :
    kapaevPositiveAiryTailPoint a ρ s ∉ kapaevMixedContour a ρ := by
  let z := kapaevPositiveAiryTailPoint a ρ s
  have hA := h.positiveScale
  have hρ := h.positiveRadius
  have hr := add_pos hρ hs.1
  let C : Set ℂ := {w | ‖w + 2 * (a : ℂ)‖ = a * ρ}
  have hC : IsClosed C := isClosed_eq (continuous_id.add continuous_const).norm continuous_const
  have hCircle : closure (range (kapaevMatchingCircle a (a * ρ))) ⊆ C := by
    apply closure_minimal _ hC
    rintro _ ⟨θ, rfl⟩
    change ‖kapaevMatchingCircle a (a * ρ) θ + 2 * (a : ℂ)‖ = _
    rw [matchingCircle_shift, norm_kapaevMatchingCircleDisplacement (mul_nonneg hA.le hρ.le)]
  have hzC : z ∉ C := by
    change ‖z + 2 * (a : ℂ)‖ ≠ a * ρ
    rw [positiveTail_shift_norm hA hr.le]
    exact ne_of_gt (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hs.1) hA)
  let R : Set ℂ := {w | (w + 2 * (a : ℂ)).re ≤ 0}
  have hR : IsClosed R :=
    isClosed_le (continuous_re.comp (continuous_id.add continuous_const)) continuous_const
  have hRay (ε : ℝ) (he : ε ^ 2 = 1) :
      closure ((fun t => kapaevAiryScaledLeftRay a ε (ρ + t)) '' Ioi 0) ⊆ R := by
    apply closure_minimal _ hR
    rintro _ ⟨t, ht, rfl⟩
    change (kapaevExteriorDisplacement a ε (ρ + t)).re ≤ 0
    have hT : 0 ≤ ρ + t := add_nonneg hρ.le (show 0 < t from ht).le
    rw [re_kapaevExteriorDisplacement hA he hT]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hA.le hT)) (by norm_num)
  have hzR : z ∉ R := by
    change ¬(z + 2 * (a : ℂ)).re ≤ 0
    rw [positiveTail_shift_re]
    exact not_le.mpr (mul_pos hA hr)
  let S : Set ℂ := {w | a ≤ w.re}
  have hS : IsClosed S := isClosed_le continuous_const continuous_re
  have hSaddle : closure (range (saddleContour a)) ⊆ S := by
    apply closure_minimal _ hS
    rintro _ ⟨q, rfl⟩
    exact saddleContour_re_lower hA q
  have hzS : z ∉ S := by
    change ¬a ≤ z.re
    have hB : a * (ρ + s) < 3 * a := by
      rw [mul_comm 3]
      exact mul_lt_mul_of_pos_left (by linarith only [hs.2]) hA
    simp only [z, kapaevPositiveAiryTailPoint, ofReal_re]
    linarith only [hB]
  intro hz
  rcases hz with ((hZ | hZ) | hZ) | hZ
  · exact hzC (hCircle hZ)
  · exact hzR (hRay 1 (by norm_num) hZ)
  · exact hzR (hRay (-1) (by norm_num) hZ)
  · exact hzS (hSaddle hZ)

/-- Outside the circle's positive junction the new term is analytic through the receiving circle. -/
theorem kapaevMatchingCircle_notMem_closedPositiveTail {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {θ : AddCircle (1 : ℝ)} (hθ : θ ≠ 0) :
    kapaevMatchingCircle a (a * ρ) θ ∉ kapaevClosedPositiveTail a ρ := by
  rintro ⟨s, hs, hEq⟩
  have hA := h.positiveScale
  have hr := h.positiveRadius
  have hShift := congrArg (fun z : ℂ => z + 2 * (a : ℂ)) hEq
  have hN := congrArg (‖·‖) hShift
  change ‖kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ)‖ =
    ‖kapaevMatchingCircle a (a * ρ) θ + 2 * (a : ℂ)‖ at hN
  rw [positiveTail_shift_norm hA (add_nonneg hr.le hs.1), matchingCircle_shift,
    norm_kapaevMatchingCircleDisplacement (mul_nonneg hA.le hr.le)] at hN
  have hs₀ : s = 0 := add_left_cancel (by
    simpa only [add_zero] using mul_left_cancel₀ hA.ne' hN)
  change kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ) =
    kapaevMatchingCircle a (a * ρ) θ + 2 * (a : ℂ) at hShift
  rw [hs₀, kapaevPositiveAiryTailPoint_eq, sub_add_cancel, add_zero, matchingCircle_shift] at hShift
  have hF : fourier 1 θ = fourier 1 (0 : AddCircle (1 : ℝ)) := by
    have hR : ((a * ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mul_pos hA hr).ne'
    apply mul_left_cancel₀ hR
    simpa only [kapaevMatchingCircleDisplacement, fourier_eval_zero, mul_one] using hShift.symm
  let C := AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num : (1 : ℝ) ≠ 0)
  apply hθ
  apply C.injective
  apply Subtype.ext
  simpa only [C, AddCircle.homeomorphCircle_apply, ← fourier_one] using hF

/-- The original exterior rays stay wholly outside the new finite component. -/
theorem kapaevExteriorPoint_notMem_closedPositiveTail {a ε ρ t : ℝ}
    (h : KapaevMixedContourScale a ρ) (he : ε ^ 2 = 1) (ht : 0 ≤ t) :
    kapaevAiryScaledLeftRay a ε (ρ + t) ∉ kapaevClosedPositiveTail a ρ := by
  rintro ⟨s, hs, hEq⟩
  have hA := h.positiveScale
  have hR := re_kapaevExteriorDisplacement hA he (add_nonneg h.positiveRadius.le ht)
  have hP := positiveTail_shift_re a ρ s
  rw [hEq] at hP
  change (kapaevExteriorDisplacement a ε (ρ + t)).re = _ at hP
  rw [hR] at hP
  nlinarith only [hP, mul_pos hA (add_pos_of_pos_of_nonneg h.positiveRadius hs.1),
    mul_pos hA (add_pos_of_pos_of_nonneg h.positiveRadius ht)]

/-- The only saddle point belonging to the new finite component is its center. -/
theorem kapaevSaddlePoint_notMem_closedPositiveTail {a ρ q : ℝ}
    (h : KapaevMixedContourScale a ρ) (hq : q ≠ 0) :
    saddleContour a q ∉ kapaevClosedPositiveTail a ρ := by
  rintro ⟨s, _, hEq⟩
  have hi := congrArg Complex.im hEq
  change (kapaevPositiveAiryTailPoint a ρ s).im = (saddleContour a q).im at hi
  rw [kapaevPositiveAiryTailPoint, ofReal_im, saddleContour_im] at hi
  have hP : saddleP q ≠ 0 := (zero_lt_one.trans_le (saddleP_ge_one q)).ne'
  exact (mul_ne_zero (mul_ne_zero (by linarith only [h.positiveScale]) hP) hq) hi.symm

end WP.Analysis.PainleveKapaevSaddleActual
