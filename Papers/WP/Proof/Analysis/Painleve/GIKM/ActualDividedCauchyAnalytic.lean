import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCircleCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorCauchyGerm
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedPositiveSegmentCauchy

/-! Holomorphy off the closed supports of the five actual additive Cauchy terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex Filter Matrix MeasureTheory Metric Set PainleveKapaevActual
open PainleveCauchyActual
open scoped Topology Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The whole positive real segment of the original divided contour. -/
def actualDividedPositiveSegmentSupport (a ρ : ℝ) : Set ℂ :=
  Complex.ofReal '' Icc (a * ρ - 2 * a) a

/-- The original closed exterior ray in its literal inverse coordinate. -/
def actualDividedExteriorSupport (a ρ : ℝ) (upper : Bool) : Set ℂ :=
  {z | (actualExteriorHolomorphicInverse a upper z).im = 0 ∧
    a * ρ / 2 ≤ (actualExteriorHolomorphicInverse a upper z).re}

theorem isClosed_actualDividedPositiveSegmentSupport (a ρ : ℝ) :
    IsClosed (actualDividedPositiveSegmentSupport a ρ) :=
  (isCompact_Icc.image continuous_ofReal).isClosed

theorem isClosed_actualDividedExteriorSupport (a ρ : ℝ) (upper : Bool) :
    IsClosed (actualDividedExteriorSupport a ρ upper) := by
  have h : Continuous (actualExteriorHolomorphicInverse a upper) := by
    unfold actualExteriorHolomorphicInverse
    fun_prop
  exact (isClosed_eq (continuous_im.comp h) continuous_const).inter
    (isClosed_le continuous_const (continuous_re.comp h))

theorem actualDividedExteriorSupport_eq_image (a ρ : ℝ) (upper : Bool) :
    actualDividedExteriorSupport a ρ upper =
      (fun t : ℝ => actualExteriorHolomorphicChart a upper (t : ℂ)) '' Ici (a * ρ / 2) := by
  ext z
  constructor
  · intro hz
    let w := actualExteriorHolomorphicInverse a upper z
    have hReal : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simpa using hz.1.symm)
    refine ⟨w.re, hz.2, ?_⟩
    change actualExteriorHolomorphicChart a upper ((w.re : ℝ) : ℂ) = z
    rw [hReal]
    exact actualExteriorHolomorphicChart_inverse a upper z
  · rintro ⟨t, ht, rfl⟩
    change (actualExteriorHolomorphicInverse a upper
      (actualExteriorHolomorphicChart a upper (t : ℂ))).im = 0 ∧
      a * ρ / 2 ≤ (actualExteriorHolomorphicInverse a upper
        (actualExteriorHolomorphicChart a upper (t : ℂ))).re
    rw [actualExteriorHolomorphicInverse_chart, ofReal_im, ofReal_re]
    exact ⟨rfl, ht⟩

theorem actualDividedSaddleCauchy_analyticOff {a : ℝ}
    (ha : 0 < a) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) :
    AnalyticOnNhd ℂ (actualDividedSaddleCauchy a x i j) (range (saddleContour a))ᶜ := by
  intro z hz
  apply analyticAt_const.mul
  exact offContourCauchyIntegral_analytic (saddleContour_continuous a).measurable
    (actual_divided_saddle_oriented_jump_integrable ha hx hZero i j)
    (saddleContour_isClosed_range ha) (.of_forall fun t => mem_range_self t) z hz

theorem actualDividedExteriorCauchy_analyticOff {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (upper : Bool) (i j : Fin 2) :
    AnalyticOnNhd ℂ (actualDividedExteriorCauchy a ρ x upper i j)
      (actualDividedExteriorSupport a ρ upper)ᶜ := by
  let γ (t : ℝ) := actualExteriorHolomorphicChart a upper (t : ℂ)
  let l := a * ρ / 2
  let μ := (volume : Measure ℝ).restrict (Ici l)
  have hγ : Continuous γ := by unfold γ actualExteriorHolomorphicChart; fun_prop
  have hg : Integrable (actualExteriorAdditiveEntry a x upper i j) μ :=
    actual_divided_exterior_jump_integrableOn h.positiveScale
      (half_pos (mul_pos h.positiveScale h.positiveRadius)) hx hZero upper i j
  have hSupp : ∀ᵐ t ∂μ, γ t ∈ actualDividedExteriorSupport a ρ upper := by
    rw [actualDividedExteriorSupport_eq_image]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ici (a := l))] with t ht
    exact ⟨t, ht, rfl⟩
  intro z hz
  apply analyticAt_const.mul
  exact offContourCauchyIntegral_analytic hγ.measurable (hg.const_mul _)
    (isClosed_actualDividedExteriorSupport a ρ upper) hSupp z hz

/-- The actual additive density is integrable on the complete positive segment. -/
theorem integrableOn_actualDividedPositiveSegmentJump {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (i j : Fin 2) : IntegrableOn (fun t : ℝ =>
      actualDividedSaddleBranch a x (-1) (t : ℂ) i j -
        actualDividedSaddleBranch a x 2 (t : ℂ) i j) (Icc (a * ρ - 2 * a) a) := by
  let l := a * ρ - 2 * a
  let f (k : ℤ) (t : ℝ) := actualDividedSaddleBranch a x k (t : ℂ) i j
  have hCont (k : ℤ) : ContinuousOn (f k) (Icc l a) := by
    intro t ht
    have hSlit : (t : ℂ) + 2 * (a : ℂ) ∈ slitPlane := by
      left
      simp only [add_re, ofReal_re, mul_re, ofReal_im, mul_zero, sub_zero]
      norm_num
      have hPos := mul_pos h.positiveScale h.positiveRadius
      dsimp only [l] at ht
      linarith [ht.1]
    exact (((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
      (actualDividedSaddleBranch_analyticAt hx k hSlit) i) j).continuousAt).comp
      continuous_ofReal.continuousAt).continuousWithinAt
  exact ((hCont (-1)).sub (hCont 2)).integrableOn_compact isCompact_Icc

theorem actualDividedPositiveSegmentCauchy_analyticOff {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (i j : Fin 2) :
    AnalyticOnNhd ℂ (actualDividedPositiveSegmentCauchy a ρ x i j)
      (actualDividedPositiveSegmentSupport a ρ)ᶜ := by
  let l := a * ρ - 2 * a
  let μ := (volume : Measure ℝ).restrict (Icc l a)
  have hf := integrableOn_actualDividedPositiveSegmentJump h hx i j
  have hSupp : ∀ᵐ t : ℝ ∂μ, (t : ℂ) ∈ actualDividedPositiveSegmentSupport a ρ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    exact ⟨t, ht, rfl⟩
  intro z hz
  apply analyticAt_const.mul
  exact offContourCauchyIntegral_analytic continuous_ofReal.measurable hf
    (isClosed_actualDividedPositiveSegmentSupport a ρ) hSupp z hz

/-- The actual angular density is integrable with the literal oriented line element. -/
theorem integrable_actualDividedOrientedCircleJump {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (i j : Fin 2) : Integrable (fun t : AddCircle (1 : ℝ) =>
      (circleCauchyPoint (-2 * (a : ℂ)) (a * ρ) t - (-2 * (a : ℂ))) *
        actualDividedCircleAdditiveJump a ρ x i j t) haarAddCircle := by
  let c := -2 * (a : ℂ)
  let R := a * ρ
  let γ := circleCauchyPoint c R
  let f := actualDividedCircleAdditiveJump a ρ x i j
  have hR := mul_pos h.positiveScale h.positiveRadius
  have hγ : Continuous γ := continuous_const.add (continuous_const.mul (map_continuous _))
  have hw : Continuous (fun t => γ t - c) := hγ.sub continuous_const
  have hNorm (t : AddCircle (1 : ℝ)) : ‖γ t - c‖ = R := by
    change ‖c + (R : ℂ) * fourier 1 t - c‖ = R
    rw [add_sub_cancel_left, norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
  have hf : Integrable f haarAddCircle := integrable_actualDividedCircleAdditiveJump h hx i j
  refine (hf.norm.const_mul R).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun t => ?_)
  change ‖(γ t - c) * f t‖ ≤ R * ‖f t‖
  rw [norm_mul, hNorm]

theorem actualDividedCircleCauchy_analyticOff {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (i j : Fin 2) : AnalyticOnNhd ℂ (actualDividedCircleCauchy a ρ x i j)
      (sphere (-2 * (a : ℂ)) (a * ρ))ᶜ := by
  let c := -2 * (a : ℂ)
  let R := a * ρ
  let γ := circleCauchyPoint c R
  have hR := mul_pos h.positiveScale h.positiveRadius
  have hγ : Continuous γ := continuous_const.add (continuous_const.mul (map_continuous _))
  have hNorm (t : AddCircle (1 : ℝ)) : ‖γ t - c‖ = R := by
    change ‖c + (R : ℂ) * fourier 1 t - c‖ = R
    rw [add_sub_cancel_left, norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
  have hwf := integrable_actualDividedOrientedCircleJump h hx i j
  have hSupp : ∀ᵐ t ∂haarAddCircle, γ t ∈ sphere c R :=
    .of_forall fun t => mem_sphere.mpr ((dist_eq_norm (γ t) c).trans (hNorm t))
  exact offContourCauchyIntegral_analytic hγ.measurable hwf isClosed_sphere hSupp

end WP.Analysis.PainleveKapaevSaddleActual
