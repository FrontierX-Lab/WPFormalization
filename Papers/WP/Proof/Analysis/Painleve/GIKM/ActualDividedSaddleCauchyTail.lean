import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleLocalCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.OffContourCauchyIntegral

/-! The full physical saddle Cauchy integral has the same local subtraction germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual PainleveCauchyActual
open scoped Topology Interval Matrix.Norms.Elementwise

/-- The actual additive jump on the two original smooth halves of the saddle. -/
def actualDividedSaddleAdditiveJump (a : ℝ) (x : ℂ) (i j : Fin 2) (q : ℝ) : ℂ :=
  actualDividedSaddleBranch a x 0 (saddleContour a q) i j -
    actualDividedSaddleBranch a x (if q < 0 then -1 else 2) (saddleContour a q) i j

/-- The literal full saddle Cauchy integral with the actual oriented line element. -/
def actualDividedSaddleCauchy (a : ℝ) (x : ℂ) (i j : Fin 2) (z : ℂ) : ℂ :=
  cauchyFactor⁻¹ * offContourCauchyIntegral volume (saddleContour a)
    (fun t => saddleContourDeriv a t * actualDividedSaddleAdditiveJump a x i j t) z

/-- An integrable actual saddle density remains integrable against the off-saddle kernel. -/
theorem integrable_cauchy_saddle_oriented {a : ℝ} (ha : 0 < a)
    {g : ℝ → ℂ} (hg : Integrable g) {z : ℂ} (hz : z ∈ saddleOffContour a) :
    Integrable (fun t => g t / (saddleContour a t - z)) := by
  let d := saddleCurveDistance a z
  have hpos := saddleCurveDistance_pos ha hz
  have hInv : Measurable (fun t => (saddleContour a t - z)⁻¹) := by
    convert (measurable_const (a := (1 : ℂ))).div
      ((saddleContour_continuous a).measurable.sub_const z) using 1
    funext t
    exact (one_div (saddleContour a t - z)).symm
  have hM : AEStronglyMeasurable (fun t => g t / (saddleContour a t - z)) := by
    simp only [div_eq_mul_inv]
    exact hg.aestronglyMeasurable.mul hInv.aestronglyMeasurable
  refine (hg.norm.div_const d).mono' hM (.of_forall fun t => ?_)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos (saddleCurveDistance_le a z t)

/-- Subtracting the full Cauchy integral of the original saddle jump gives an analytic germ
at each nonjunction point. The integrable input is the exact oriented jump. -/
theorem actualDividedSaddle_fullCauchy_subtraction_germ {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    {q : ℝ} (hq : q ≠ 0) (i j : Fin 2)
    (hg : Integrable (fun t =>
      saddleContourDeriv a t * actualDividedSaddleAdditiveJump a x i j t)) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (q : ℂ) ∧
      ∀ᶠ z in 𝓝 (q : ℂ), z.im ≠ 0 →
        actualKapaevDeformedCorrection a ρ x (saddleContourHolomorphic a z) i j -
          actualDividedSaddleCauchy a x i j (saddleContourHolomorphic a z) = E z := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hSign, E, hE, hLoc⟩ :=
    actualDividedSaddle_localCauchy_subtraction_germ h hx hq i j
  let φ := saddleContourHolomorphic a
  let g (t : ℝ) := saddleContourDeriv a t * actualDividedSaddleAdditiveJump a x i j t
  let S := Ioo b₁ b₂
  let T := saddleContour a '' Sᶜ
  let C := offContourCauchyIntegral (volume.restrict Sᶜ) (saddleContour a) g
  have hT : IsClosed T := (saddleContour_isProperMap h.positiveScale).isClosedMap _
    isOpen_Ioo.isClosed_compl
  have hNot : saddleContour a q ∈ Tᶜ := by
    rintro ⟨t, ht, he⟩
    have htq := (saddleContour_injective h.positiveScale) he
    subst t
    exact ht ⟨hb₁, hb₂⟩
  have hSupp : ∀ᵐ t ∂((volume : Measure ℝ).restrict Sᶜ), saddleContour a t ∈ T := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo.compl] with t ht
    exact ⟨t, ht, rfl⟩
  have hC : AnalyticAt ℂ C (saddleContour a q) :=
    offContourCauchyIntegral_analytic (saddleContour_continuous a).measurable
      (hg.mono_measure Measure.restrict_le_self) hT hSupp _ hNot
  have hφ : AnalyticAt ℂ φ (q : ℂ) := saddleContourHolomorphic_analyticAt a q
  have heq : φ (q : ℂ) = saddleContour a q := saddleContourHolomorphic_real a q
  have hTail : AnalyticAt ℂ (fun z => cauchyFactor⁻¹ * C (φ z)) (q : ℂ) :=
    analyticAt_const.mul (hC.comp_of_eq hφ heq)
  refine ⟨fun z => E z - cauchyFactor⁻¹ * C (φ z), hE.sub hTail, ?_⟩
  filter_upwards [hLoc, eventually_saddleContourHolomorphic_sides h.positiveScale q]
    with z hz hSides hi
  have hOff : φ z ∈ saddleOffContour a := by
    rcases lt_or_gt_of_ne hi with hn | hp
    · exact saddleMinusSide_off a (hSides.2 hn)
    · exact saddlePlusSide_off a (hSides.1 hp)
  have hDenom := integrable_cauchy_saddle_oriented h.positiveScale hg hOff
  have hSplit := (integral_add_compl (measurableSet_Ioo (a := b₁) (b := b₂)) hDenom).symm
  change (∫ t, g t / (saddleContour a t - φ z)) =
      (∫ t in S, g t / (saddleContour a t - φ z)) + C (φ z) at hSplit
  change actualKapaevDeformedCorrection a ρ x (φ z) i j - _ =
      E z - cauchyFactor⁻¹ * C (φ z)
  rw [actualDividedSaddleCauchy, offContourCauchyIntegral,
    show saddleContourHolomorphic a z = φ z from rfl, hSplit, mul_add, sub_add_eq_sub_sub]
  congr 1
  rw [← hz hi]
  congr 2
  rw [intervalIntegral.integral_of_le (hb₁.trans hb₂).le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hAB : t ∈ [[b₁, b₂]] := uIcc_of_le (hb₁.trans hb₂).le ▸ Ioo_subset_Icc_self ht
  rcases lt_or_ge t 0 with htN | htP
  · have hqN := (hSign t hAB).mp htN
    simp [g, φ, actualDividedSaddleAdditiveJump, htN, hqN]
  · have hqP : ¬ q < 0 := fun hqN => htP.not_gt ((hSign t hAB).mpr hqN)
    simp [g, φ, actualDividedSaddleAdditiveJump, htP.not_gt, hqP]

end WP.Analysis.PainleveKapaevSaddleActual
