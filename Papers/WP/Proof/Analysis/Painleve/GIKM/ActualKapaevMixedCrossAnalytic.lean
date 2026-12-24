import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedTraceComponents

/-! Holomorphic cross terms through the original receiving components. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Set PainleveCauchyActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private lemma notMem_closure_of_uniform_distance {K : Set ℂ} {z : ℂ} {d : ℝ} (hd : 0 < d)
    (h : ∀ w ∈ K, d ≤ ‖w - z‖) : z ∉ closure K := by
  have hClosed : IsClosed {w : ℂ | d ≤ ‖w - z‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  intro hz
  have hN := (closure_minimal h hClosed) hz
  change d ≤ ‖z - z‖ at hN
  simp only [sub_self, norm_zero, not_le.mpr hd] at hN

private lemma saddle_notMem_circle_closure {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (q : ℝ) :
    saddleContour a q ∉ closure (range (kapaevMatchingCircle a (a * ρ))) := by
  have hR : a * ρ ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  apply notMem_closure_of_uniform_distance (d := a / 2 * (1 + q ^ 2))
    (by positivity [h.positiveScale])
  rintro _ ⟨θ, rfl⟩
  rw [norm_sub_rev]
  exact kapaevMatchingCircle_saddle_distance h.positiveScale
    (mul_nonneg h.positiveScale.le h.positiveRadius.le) hR θ q

private lemma saddle_notMem_exterior_closure {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (q : ℝ) :
    saddleContour a q ∉ closure ((fun s => kapaevAiryScaledLeftRay a ε (ρ + s)) '' Ioi 0) := by
  apply notMem_closure_of_uniform_distance (d := a / 2 * (1 + q ^ 2))
    (by positivity [h.positiveScale])
  rintro _ ⟨s, hs, rfl⟩
  have hs₀ : 0 < s := hs
  have hr := add_nonneg h.positiveRadius.le hs₀.le
  rw [norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr)
    (by positivity [h.positiveScale])).trans
      (kapaevAiryScaledLeftRay_saddle_distance h.positiveScale he hr q)

private lemma circle_notMem_saddle_closure {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (θ : AddCircle (1 : ℝ)) :
    kapaevMatchingCircle a (a * ρ) θ ∉ closure (range (saddleContour a)) := by
  have hR : a * ρ ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  apply notMem_closure_of_uniform_distance (d := a / 2) (by positivity [h.positiveScale])
  rintro _ ⟨q, rfl⟩
  exact (by nlinarith only [sq_nonneg q, mul_nonneg h.positiveScale.le (sq_nonneg q)] :
    a / 2 ≤ a / 2 * (1 + q ^ 2)).trans
    (kapaevMatchingCircle_saddle_distance h.positiveScale
      (mul_nonneg h.positiveScale.le h.positiveRadius.le) hR θ q)

private lemma circle_notMem_exterior_closure {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (θ : AddCircle (1 : ℝ))
    (hθ : kapaevAiryLeftHalfDirection ε ^ 2 ≠ fourier 1 θ) :
    kapaevMatchingCircle a (a * ρ) θ ∉
      closure ((fun s => kapaevAiryScaledLeftRay a ε (ρ + s)) '' Ioi 0) := by
  let b := ρ * ‖kapaevAiryLeftHalfDirection ε ^ 2 - fourier 1 θ‖
  have hb : 0 < b := mul_pos h.positiveRadius (norm_pos_iff.mpr (sub_ne_zero.mpr hθ))
  apply notMem_closure_of_uniform_distance (d := a / 2 * b) (by positivity [h.positiveScale])
  rintro _ ⟨s, hs, rfl⟩
  have hs₀ : 0 < s := hs
  exact (mul_le_mul_of_nonneg_left
    (show b ≤ ρ + s - ρ + b by linarith only [hs₀]) (by positivity [h.positiveScale])).trans
    (kapaev_airyleft_matching_circle_junction_distance h.positiveScale he
      h.positiveRadius.le (le_add_of_nonneg_right hs₀.le) θ)

private lemma exterior_notMem_circle_closure {a ε ρ s : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (hs : 0 < s) :
    kapaevAiryScaledLeftRay a ε (ρ + s) ∉
      closure (range (kapaevMatchingCircle a (a * ρ))) := by
  apply notMem_closure_of_uniform_distance (d := a / 2 * s) (by positivity [h.positiveScale])
  rintro _ ⟨θ, rfl⟩
  rw [norm_sub_rev]
  have hB := kapaev_airyleft_matching_circle_junction_distance h.positiveScale he
    h.positiveRadius.le (le_add_of_nonneg_right hs.le) θ
  rw [add_sub_cancel_left] at hB
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity [h.positiveRadius]))
    (by positivity [h.positiveScale])).trans hB

private lemma exterior_notMem_saddle_closure {a ε ρ s : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (hs : 0 < s) :
    kapaevAiryScaledLeftRay a ε (ρ + s) ∉ closure (range (saddleContour a)) := by
  apply notMem_closure_of_uniform_distance (d := a / 2) (by positivity [h.positiveScale])
  rintro _ ⟨q, rfl⟩
  have hr := add_nonneg h.positiveRadius.le hs.le
  exact (by nlinarith only [mul_nonneg h.positiveScale.le (sq_nonneg q),
    mul_nonneg h.positiveScale.le hr] : a / 2 ≤ a / 2 * (1 + q ^ 2 + (ρ + s))).trans
      (kapaevAiryScaledLeftRay_saddle_distance h.positiveScale he hr q)

private lemma exterior_notMem_other_exterior_closure {a ε δ ρ s : ℝ}
    (h : KapaevMixedContourScale a ρ) (he : ε ^ 2 = 1) (hd : δ ^ 2 = 1)
    (hNe : ε ≠ δ) (hs : 0 < s) :
    kapaevAiryScaledLeftRay a ε (ρ + s) ∉
      closure ((fun t => kapaevAiryScaledLeftRay a δ (ρ + t)) '' Ioi 0) := by
  let u := kapaevAiryLeftHalfDirection ε ^ 2
  let v := kapaevAiryLeftHalfDirection δ ^ 2
  have hD : 0 < ‖u - v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (kapaevAiryLeftRay_tangents_ne hNe))
  apply notMem_closure_of_uniform_distance (d := a * (‖u - v‖ / 2 * s))
    (by positivity [h.positiveScale])
  rintro _ ⟨t, ht, rfl⟩
  have ht₀ : 0 < t := ht
  have hChord := norm_ray_difference_ge_half_angle
    (norm_kapaevAiryLeftRay_tangent he) (norm_kapaevAiryLeftRay_tangent hd)
    (add_nonneg h.positiveRadius.le hs.le) (add_nonneg h.positiveRadius.le ht₀.le)
  have hE : kapaevAiryScaledLeftRay a ε (ρ + s) - kapaevAiryScaledLeftRay a δ (ρ + t) =
      (a : ℂ) * (((ρ + s : ℝ) : ℂ) * u - ((ρ + t : ℝ) : ℂ) * v) := by
    unfold kapaevAiryScaledLeftRay
    dsimp only [u, v]
    ring
  change a * (‖u - v‖ / 2 * s) ≤
    ‖kapaevAiryScaledLeftRay a δ (ρ + t) - kapaevAiryScaledLeftRay a ε (ρ + s)‖
  rw [norm_sub_rev (kapaevAiryScaledLeftRay a δ (ρ + t)), hE, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos h.positiveScale]
  apply mul_le_mul_of_nonneg_left _ h.positiveScale.le
  exact (mul_le_mul_of_nonneg_left (by linarith only [h.positiveRadius, ht₀]) (by positivity)).trans
    hChord

theorem analyticAt_mixedSaddleCrossTerms {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) (q : ℝ) :
    AnalyticAt ℂ (kapaevMixedCircleCauchy a ρ f) (saddleContour a q) ∧
    AnalyticAt ℂ (kapaevMixedExteriorCauchy a 1 ρ f.1.2.1) (saddleContour a q) ∧
    AnalyticAt ℂ (kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2) (saddleContour a q) := by
  refine ⟨kapaevMixedCircleComponent_analytic a ρ f.1.1 _ (saddle_notMem_circle_closure h q),
    analyticAt_const.mul (kapaevMixedExteriorComponent_analytic h (ε := 1) (by norm_num)
      f.1.2.1 _ (saddle_notMem_exterior_closure h (by norm_num) q)),
    analyticAt_const.mul (kapaevMixedExteriorComponent_analytic h (ε := -1) (by norm_num)
      f.1.2.2 _ (saddle_notMem_exterior_closure h (by norm_num) q))⟩

theorem analyticAt_mixedCircleCrossTerms {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) (θ : AddCircle (1 : ℝ))
    (hPos : kapaevAiryLeftHalfDirection 1 ^ 2 ≠ fourier 1 θ)
    (hNeg : kapaevAiryLeftHalfDirection (-1) ^ 2 ≠ fourier 1 θ) :
    let z := kapaevMatchingCircle a (a * ρ) θ
    AnalyticAt ℂ (kapaevMixedExteriorCauchy a 1 ρ f.1.2.1) z ∧
    AnalyticAt ℂ (kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2) z ∧
    AnalyticAt ℂ (kapaevMixedSaddleCauchy a f) z := by
  exact ⟨analyticAt_const.mul (kapaevMixedExteriorComponent_analytic h (ε := 1) (by norm_num)
      f.1.2.1 _ (circle_notMem_exterior_closure h (by norm_num) θ hPos)),
    analyticAt_const.mul (kapaevMixedExteriorComponent_analytic h (ε := -1) (by norm_num)
      f.1.2.2 _ (circle_notMem_exterior_closure h (by norm_num) θ hNeg)),
    analyticAt_const.mul (kapaevMixedSaddleComponent_analytic h.large f.2 _
      (circle_notMem_saddle_closure h θ))⟩

theorem analyticAt_mixedExteriorCrossTerms {a ε δ ρ s : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (hd : δ ^ 2 = 1) (hNe : ε ≠ δ) (hs : 0 < s)
    (f : KapaevMixedDensity) (other : CauchyHalfRayL2) :
    let z := kapaevAiryScaledLeftRay a ε (ρ + s)
    AnalyticAt ℂ (kapaevMixedCircleCauchy a ρ f) z ∧
    AnalyticAt ℂ (kapaevMixedExteriorCauchy a δ ρ other) z ∧
    AnalyticAt ℂ (kapaevMixedSaddleCauchy a f) z := by
  exact ⟨kapaevMixedCircleComponent_analytic a ρ f.1.1 _ (exterior_notMem_circle_closure h he hs),
    analyticAt_const.mul (kapaevMixedExteriorComponent_analytic h hd other _
      (exterior_notMem_other_exterior_closure h he hd hNe hs)),
    analyticAt_const.mul (kapaevMixedSaddleComponent_analytic h.large f.2 _
      (exterior_notMem_saddle_closure h he hs))⟩

end WP.Analysis.PainleveKapaevSaddleActual
