import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevContourSpectralSeparation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedPhysicalCorrection
import Papers.WP.Proof.Analysis.Painleve.GIKM.OffContourCauchyIntegral
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeInverse

/-! The literal holomorphic Cauchy correction on the complete mixed contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory Set PainleveCauchyActual PainleveKapaevActual
open PainleveSpectralConeActual
open scoped Topology NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private def circleOrientedDensity (a ρ : ℝ) (f : CircleCauchyL2) (θ : AddCircle (1 : ℝ)) : ℂ :=
  (((a * ρ : ℝ) : ℂ) * fourier 1 θ) * f θ

private def exteriorOrientedDensity (a ε ρ : ℝ) (f : CauchyHalfRayL2) (s : ℝ) : ℂ :=
  ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) * (kapaevExteriorHalfPhase a ε (ρ + s) * f s)

private def saddleOrientedDensity (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) : ℂ :=
  (saddleContourDeriv a s * kapaevSaddleHalfPhase a s) * f s

private lemma circleOrientedDensity_integrable (a ρ : ℝ) (f : CircleCauchyL2) :
    Integrable (circleOrientedDensity a ρ f) angularMeasure := by
  have hf : Integrable f angularMeasure := (Lp.memLp f).integrable (by norm_num)
  have hFourier := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  apply (hf.norm.const_mul ‖((a * ρ : ℝ) : ℂ)‖).mono'
  · exact (hFourier.const_mul _ |>.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  · apply ae_of_all
    intro θ
    simp only [circleOrientedDensity, norm_mul, fourier_apply, Circle.norm_coe, mul_one, le_rfl]

private lemma exteriorOrientedDensity_integrable {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) :
    Integrable (exteriorOrientedDensity a ε ρ f) rayMeasure := by
  have hPhase := kapaevExteriorHalfPhase_memLp h.large he h.positiveRadius h.physicalRadius
  have hProd := hPhase.integrable_mul (Lp.memLp f)
  exact hProd.const_mul _

/-- The original saddle line element weighted by its half phase is square-integrable. -/
theorem kapaevSaddleTangentHalfPhase_memLp {a : ℝ} (ha : 1 ≤ a) :
    MemLp (fun q => saddleContourDeriv a q * kapaevSaddleHalfPhase a q) 2 volume := by
  let k := (144 / 5 : ℝ) * saddleScale a
  let e := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  have ha₀ := zero_lt_one.trans_le ha
  have hsc : 1 ≤ saddleScale a := by
    rw [← saddleWidth_sq ha₀]
    exact one_le_pow₀ (ha.trans (saddleWidth_ge ha))
  have hk : 2 ≤ k := by dsimp only [k]; linarith only [hsc]
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hF : Measurable (fun q => saddleContourDeriv a q * kapaevSaddleHalfPhase a q) := by
    have hC := (saddleContour_continuous a).measurable
    have hD := (continuous_saddleContourDeriv a).measurable
    unfold kapaevSaddleHalfPhase kapaevG
    fun_prop
  have hMaj := (integrable_exp_neg_mul_sq (show 0 < k by linarith only [hk])).const_mul
    ((2 * (‖saddleContourDeriv a 0‖ + 800 * a) * e) ^ 2)
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
  apply hMaj.mono' ((hF.norm.pow_const (2 : ℕ)).aestronglyMeasurable)
  apply ae_of_all
  intro q
  let C := ‖saddleContourDeriv a 0‖ + 800 * a
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hT := norm_saddleContourDeriv_sub_le ha₀.le q 0
  rw [sub_zero] at hT
  have hT' : ‖saddleContourDeriv a q‖ ≤ C * (1 + |q|) := by
    have hDiff := norm_sub_le (saddleContourDeriv a q - saddleContourDeriv a 0)
      (-saddleContourDeriv a 0)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hDiff
    dsimp only [C]
    nlinarith only [hT,hDiff,norm_nonneg (saddleContourDeriv a 0), abs_nonneg q, ha]
  have hP : 1 + |q| ≤ 2 * Real.exp (k / 2 * q ^ 2) := by
    have hq : |q| ≤ 1 + q ^ 2 := by
      nlinarith only [sq_nonneg (|q| - 1 / 2), sq_abs q]
    have hL : q ^ 2 ≤ k / 2 * q ^ 2 := by
      exact le_mul_of_one_le_left (sq_nonneg q) (by linarith only [hk])
    have hE := Real.add_one_le_exp (k / 2 * q ^ 2)
    linarith only [hq,hL,hE,sq_nonneg q]
  have hHalf : ‖saddleContourDeriv a q * kapaevSaddleHalfPhase a q‖ ≤
      (2 * C * e) * Real.exp (-(k / 2) * q ^ 2) := calc
    _ ≤ (C * (1 + |q|)) * (e * Real.exp (-k * q ^ 2)) := by
      rw [norm_mul]
      apply mul_le_mul hT' _ (norm_nonneg _) (by positivity)
      simpa only [k, e, neg_mul] using norm_kapaevSaddleHalfPhase_le ha₀ q
    _ ≤ (C * (2 * Real.exp (k / 2 * q ^ 2))) * (e * Real.exp (-k * q ^ 2)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hC) (by positivity)
    _ = _ := calc
      _ = (2 * C * e) * (Real.exp (k / 2 * q ^ 2) * Real.exp (-k * q ^ 2)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  change ‖‖saddleContourDeriv a q * kapaevSaddleHalfPhase a q‖ ^ 2‖ ≤
    (2 * C * e) ^ 2 * Real.exp (-k * q ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hHalf 2).trans_eq ?_
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  congr 2; ring

private lemma saddleOrientedDensity_integrable {a : ℝ} (ha : 1 ≤ a)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : Integrable (saddleOrientedDensity a f) :=
  (kapaevSaddleTangentHalfPhase_memLp ha).integrable_mul (Lp.memLp f)

/-- The union of the original saddle, matching circle and both closed exterior rays. -/
def kapaevMixedContour (a ρ : ℝ) : Set ℂ :=
  closure (range (kapaevMatchingCircle a (a * ρ))) ∪
    closure ((fun s => kapaevAiryScaledLeftRay a 1 (ρ + s)) '' Ioi 0) ∪
    closure ((fun s => kapaevAiryScaledLeftRay a (-1) (ρ + s)) '' Ioi 0) ∪
    closure (range (saddleContour a))

lemma kapaevMixedContour_isClosed (a ρ : ℝ) : IsClosed (kapaevMixedContour a ρ) :=
  ((isClosed_closure.union isClosed_closure).union isClosed_closure).union isClosed_closure

private lemma measurable_kapaevMatchingCircle (a ρ : ℝ) :
    Measurable (kapaevMatchingCircle a (a * ρ)) := by
  have h := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  unfold kapaevMatchingCircle circleCauchyPoint
  fun_prop

private lemma measurable_kapaevActualExteriorRay (a ε ρ : ℝ) :
    Measurable (fun s => kapaevAiryScaledLeftRay a ε (ρ + s)) := by
  unfold kapaevAiryScaledLeftRay
  fun_prop

theorem kapaevMixedCircleComponent_analytic (a ρ : ℝ) (f : CircleCauchyL2) :
    AnalyticOnNhd ℂ (offContourCauchyIntegral angularMeasure (kapaevMatchingCircle a (a * ρ))
      (fun θ => (((a * ρ : ℝ) : ℂ) * fourier 1 θ) * f θ))
      (closure (range (kapaevMatchingCircle a (a * ρ))))ᶜ :=
  offContourCauchyIntegral_analytic (measurable_kapaevMatchingCircle a ρ)
    (circleOrientedDensity_integrable a ρ f) isClosed_closure
    (.of_forall fun θ => subset_closure ⟨θ, rfl⟩)

theorem kapaevMixedExteriorComponent_analytic {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) :
    AnalyticOnNhd ℂ (offContourCauchyIntegral rayMeasure
      (fun s => kapaevAiryScaledLeftRay a ε (ρ + s))
      (fun s => ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) *
        (kapaevExteriorHalfPhase a ε (ρ + s) * f s)))
      (closure ((fun s => kapaevAiryScaledLeftRay a ε (ρ + s)) '' Ioi 0))ᶜ :=
  offContourCauchyIntegral_analytic (measurable_kapaevActualExteriorRay a ε ρ)
    (exteriorOrientedDensity_integrable h he f) isClosed_closure (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
      exact subset_closure ⟨s, hs, rfl⟩)

theorem kapaevMixedSaddleComponent_analytic {a : ℝ} (ha : 1 ≤ a)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    AnalyticOnNhd ℂ (offContourCauchyIntegral volume (saddleContour a)
      (fun s => (saddleContourDeriv a s * kapaevSaddleHalfPhase a s) * f s))
      (closure (range (saddleContour a)))ᶜ :=
  offContourCauchyIntegral_analytic (saddleContour_continuous a).measurable
    (saddleOrientedDensity_integrable ha f) isClosed_closure
    (.of_forall fun q => subset_closure ⟨q, rfl⟩)

/-- The physical Cauchy integral with the original orientation and measure on all components. -/
def kapaevMixedPhysicalCauchy (a ρ : ℝ) (f : KapaevMixedDensity) (z : ℂ) : ℂ :=
  offContourCauchyIntegral angularMeasure (kapaevMatchingCircle a (a * ρ))
    (circleOrientedDensity a ρ f.1.1) z +
    cauchyFactor⁻¹ * (offContourCauchyIntegral rayMeasure
      (fun s => kapaevAiryScaledLeftRay a 1 (ρ + s))
      (exteriorOrientedDensity a 1 ρ f.1.2.1) z +
    offContourCauchyIntegral rayMeasure (fun s => kapaevAiryScaledLeftRay a (-1) (ρ + s))
      (exteriorOrientedDensity a (-1) ρ f.1.2.2) z +
    offContourCauchyIntegral volume (saddleContour a) (saddleOrientedDensity a f.2) z)

/-- Every mixed square-integrable density gives a physical Cauchy integral
holomorphic at each point off the original four-component contour. -/
theorem kapaevMixedPhysicalCauchy_analytic {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    AnalyticOnNhd ℂ (kapaevMixedPhysicalCauchy a ρ f) (kapaevMixedContour a ρ)ᶜ := by
  intro z hz
  have hC : z ∈ (closure (range (kapaevMatchingCircle a (a * ρ))))ᶜ :=
    fun hMem => hz (Or.inl (Or.inl (Or.inl hMem)))
  have hP : z ∈ (closure ((fun s => kapaevAiryScaledLeftRay a 1 (ρ + s)) '' Ioi 0))ᶜ :=
    fun hMem => hz (Or.inl (Or.inl (Or.inr hMem)))
  have hN : z ∈ (closure ((fun s => kapaevAiryScaledLeftRay a (-1) (ρ + s)) '' Ioi 0))ᶜ :=
    fun hMem => hz (Or.inl (Or.inr hMem))
  have hS : z ∈ (closure (range (saddleContour a)))ᶜ := fun hMem => hz (Or.inr hMem)
  exact (kapaevMixedCircleComponent_analytic a ρ f.1.1 z hC).add
    (analyticAt_const.mul (((kapaevMixedExteriorComponent_analytic h (by norm_num) f.1.2.1 z hP).add
      (kapaevMixedExteriorComponent_analytic h (by norm_num) f.1.2.2 z hN)).add
        (kapaevMixedSaddleComponent_analytic h.large f.2 z hS)))

private lemma exteriorRay_separated_on_negative_axis {a ε r x : ℝ}
    (ha : 0 < a) (hε : ε ^ 2 = 1) (hr : 0 ≤ r) (hx : 8 * a ≤ x) :
    x / 4 ≤ ‖kapaevAiryScaledLeftRay a ε r - (-(x : ℂ))‖ := by
  let z := kapaevAiryScaledLeftRay a ε r
  have hRe : z.re = -2 * a - a * r / 2 := by
    dsimp only [z]
    rw [kapaevAiryScaledLeftRay_eq ha hr, kapaevAiryLeftRay_re hε,
      Real.sq_sqrt (mul_nonneg ha.le hr)]
  have hImDirection : (kapaevAiryLeftHalfDirection ε ^ 2).im = ε * Real.sqrt 3 / 2 := by
    rw [pow_two]
    norm_num [kapaevAiryLeftHalfDirection, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im]
    ring
  have hIm : z.im = a * r * (ε * Real.sqrt 3 / 2) := by
    dsimp only [z]
    rw [kapaevAiryScaledLeftRay]
    simp only [Complex.mul_im, ofReal_re, ofReal_im, sub_im, zero_mul, add_zero]
    norm_num [hImDirection]
    ring
  have hAbs : |ε| = 1 := by
    have hs := hε
    rw [← sq_abs] at hs
    nlinarith only [hs, abs_nonneg ε, sq_nonneg (|ε| - 1)]
  by_cases hz : a * r ≤ x / 2
  · have hNorm := re_le_norm (z - (-(x : ℂ)))
    rw [sub_re, neg_re, ofReal_re, hRe] at hNorm
    linarith only [hNorm, hz, hx, ha]
  · have hNorm := abs_im_le_norm (z - (-(x : ℂ)))
    rw [sub_im, neg_im, ofReal_im, neg_zero, sub_zero, hIm, abs_mul, abs_div, abs_mul,
      abs_mul, hAbs, one_mul, abs_of_pos ha, abs_of_nonneg hr,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hNorm
    have hSqrt : 1 ≤ Real.sqrt (3 : ℝ) := Real.one_le_sqrt.mpr (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hSqrt (mul_nonneg ha.le hr)
    nlinarith only [hNorm, hm, lt_of_not_ge hz]

private lemma circle_separated_on_negative_axis {a ρ x : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : 8 * a ≤ x) (θ : AddCircle (1 : ℝ)) :
    x / 4 ≤ ‖kapaevMatchingCircle a (a * ρ) θ - (-(x : ℂ))‖ := by
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  have hu := norm_kapaevMatchingCircleDisplacement
    (mul_nonneg h.positiveScale.le h.positiveRadius.le) θ
  have hD : -‖u‖ ≤ u.re := by
    have hNeg := re_le_norm (-u)
    rw [neg_re, norm_neg] at hNeg
    linarith only [hNeg]
  have hr : a * ρ ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  have hRe : (kapaevMatchingCircle a (a * ρ) θ).re = -2 * a + u.re := by
    unfold kapaevMatchingCircle circleCauchyPoint
    change (-2 * (a : ℂ) + u).re = _
    norm_num [Complex.add_re, Complex.mul_re]
  change ‖u‖ = a * ρ at hu
  have hNorm := re_le_norm (kapaevMatchingCircle a (a * ρ) θ - (-(x : ℂ)))
  rw [sub_re, neg_re, ofReal_re, hRe] at hNorm
  linarith only [hNorm, hD, hu, hr, hx, h.positiveScale]

private def kapaevNegativeInfinity : Filter ℂ := map (fun x : ℝ => -(x : ℂ)) atTop

private lemma tendsto_norm_kapaevNegativeInfinity :
    Tendsto (fun z : ℂ => ‖z‖) kapaevNegativeInfinity atTop := by
  apply tendsto_atTop.mpr
  intro r
  apply eventually_map.mpr
  filter_upwards [eventually_ge_atTop (max r 0)] with x hx
  simpa only [Function.comp_apply, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_nonneg ((le_max_right r 0).trans hx)] using (le_max_left r 0).trans hx

/-- The first Laurent coefficient, given by the oriented integrals on the four
physical contour components. -/
def kapaevMixedPhysicalCauchyCoefficient (a ρ : ℝ) (f : KapaevMixedDensity) : ℂ :=
  -(∫ θ, circleOrientedDensity a ρ f.1.1 θ ∂angularMeasure) -
    cauchyFactor⁻¹ * ((∫ s, exteriorOrientedDensity a 1 ρ f.1.2.1 s ∂rayMeasure) +
      (∫ s, exteriorOrientedDensity a (-1) ρ f.1.2.2 s ∂rayMeasure) +
      ∫ s, saddleOrientedDensity a f.2 s)

/-- With identical turning data the coefficient difference is the oriented saddle integral. -/
theorem kapaevMixedPhysicalCauchyCoefficient_sub_of_same_turning {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {f g : KapaevMixedDensity} (ht : f.1 = g.1) :
    kapaevMixedPhysicalCauchyCoefficient a ρ f - kapaevMixedPhysicalCauchyCoefficient a ρ g =
      -cauchyFactor⁻¹ * ∫ q : ℝ, (saddleContourDeriv a q * kapaevSaddleHalfPhase a q) *
        (f.2 q - g.2 q) := by
  have hSub :
      (∫ q : ℝ, (saddleContourDeriv a q * kapaevSaddleHalfPhase a q) * (f.2 q - g.2 q)) =
        (∫ q : ℝ, saddleOrientedDensity a f.2 q) - ∫ q : ℝ, saddleOrientedDensity a g.2 q := by
    rw [← integral_sub (saddleOrientedDensity_integrable h.large f.2)
      (saddleOrientedDensity_integrable h.large g.2)]
    congr 1
    funext q
    exact mul_sub _ _ _
  rw [hSub]
  simp only [kapaevMixedPhysicalCauchyCoefficient, ht]
  ring

private lemma norm_sub_separated_of_near_negative {z w : ℂ}
    (hNear : ‖z - (-(‖z‖ : ℂ))‖ ≤ ‖z‖ / 8)
    (hAt : ‖z‖ / 4 ≤ ‖w - (-(‖z‖ : ℂ))‖) :
    (1 / 8 : ℝ) * ‖z‖ ≤ ‖w - z‖ := by
  have h := norm_add_le (w - z) (z - (-(‖z‖ : ℂ)))
  rw [sub_add_sub_cancel] at h
  linarith only [hNear, hAt, h]

/-- The same oriented first coefficient is recovered in the spectral
directions that stay proportionally close to the negative axis. -/
theorem tendsto_kapaevMixedPhysicalCauchy_coefficient_near_negative {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedDensity)
    {L : Filter ℂ} [L.IsCountablyGenerated] (hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop)
    (hNear : ∀ᶠ z in L, ‖z - (-(‖z‖ : ℂ))‖ ≤ ‖z‖ / 8) :
    Tendsto (fun z => z * kapaevMixedPhysicalCauchy a ρ f z) L
      (𝓝 (kapaevMixedPhysicalCauchyCoefficient a ρ f)) := by
  have hLarge := hInf.eventually_ge_atTop (8 * a)
  have hC := tendsto_mul_offContourCauchyIntegral
    (measurable_kapaevMatchingCircle a ρ) (circleOrientedDensity_integrable a ρ f.1.1)
    hInf (d := 1 / 8) (by norm_num) (by
      filter_upwards [hLarge, hNear] with z hz hN
      exact .of_forall fun θ => norm_sub_separated_of_near_negative hN
        (circle_separated_on_negative_axis h hz θ))
  have hR (ε : ℝ) (he : ε ^ 2 = 1) (g : CauchyHalfRayL2) :=
    tendsto_mul_offContourCauchyIntegral (measurable_kapaevActualExteriorRay a ε ρ)
      (exteriorOrientedDensity_integrable h he g) hInf (d := 1 / 8) (by norm_num) (by
        filter_upwards [hLarge, hNear] with z hz hN
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
        exact norm_sub_separated_of_near_negative hN
          (exteriorRay_separated_on_negative_axis h.positiveScale he
            (add_nonneg h.positiveRadius.le (show 0 < s from hs).le) hz))
  have hS := tendsto_mul_offContourCauchyIntegral (saddleContour_continuous a).measurable
    (saddleOrientedDensity_integrable h.large f.2) hInf (d := 1 / 8) (by norm_num) (by
      filter_upwards [hNear] with z hN
      apply ae_of_all
      intro s
      apply norm_sub_separated_of_near_negative hN
      have hp := re_le_norm (saddleContour a s - (-(‖z‖ : ℂ)))
      rw [sub_re, neg_re, ofReal_re] at hp
      linarith only [hp, saddleContour_re_lower h.positiveScale s, h.positiveScale, norm_nonneg z])
  have hLimit := hC.add ((((hR 1 (by norm_num) f.1.2.1).add
    (hR (-1) (by norm_num) f.1.2.2)).add hS).const_mul cauchyFactor⁻¹)
  have he : -(∫ θ, circleOrientedDensity a ρ f.1.1 θ ∂angularMeasure) + cauchyFactor⁻¹ *
      (-(∫ s, exteriorOrientedDensity a 1 ρ f.1.2.1 s ∂rayMeasure) +
       -(∫ s, exteriorOrientedDensity a (-1) ρ f.1.2.2 s ∂rayMeasure) +
       -(∫ s, saddleOrientedDensity a f.2 s)) = kapaevMixedPhysicalCauchyCoefficient a ρ f := by
    unfold kapaevMixedPhysicalCauchyCoefficient
    ring
  rw [he] at hLimit
  refine hLimit.congr fun z => ?_
  simp only [kapaevMixedPhysicalCauchy]
  ring

/-- Along the original negative spectral axis, the analytic mixed integral
has exactly the original oriented mass as its first coefficient. -/
theorem tendsto_kapaevMixedPhysicalCauchy_coefficient {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedDensity) :
    Tendsto (fun x : ℝ => (-(x : ℂ)) * kapaevMixedPhysicalCauchy a ρ f (-(x : ℂ))) atTop
      (𝓝 (kapaevMixedPhysicalCauchyCoefficient a ρ f)) := by
  let L := kapaevNegativeInfinity
  let : L.IsCountablyGenerated := inferInstanceAs
    ((map (fun x : ℝ => -(x : ℂ)) atTop).IsCountablyGenerated)
  have hNear : ∀ᶠ z in L, ‖z - (-(‖z‖ : ℂ))‖ ≤ ‖z‖ / 8 := by
    apply eventually_map.mpr
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg hx, sub_self, norm_zero]
    positivity
  exact (tendsto_kapaevMixedPhysicalCauchy_coefficient_near_negative h f
    tendsto_norm_kapaevNegativeInfinity hNear).comp
      (show Tendsto (fun x : ℝ => -(x : ℂ)) atTop L from le_rfl)

private lemma tendsto_norm_power_spectralRay (θ : ℝ) :
    Tendsto (fun t : ℝ => ‖spectralConeRay (t ^ 2) θ‖) atTop atTop := by
  simpa only [spectralConeRay_norm (sq_nonneg _)] using
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)

/-- The first coefficient holds on actual spectral rays on either side
of the negative axis with the same numerical normalization. -/
theorem tendsto_kapaevMixedPhysicalCauchy_spectralRay_coefficient {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedDensity)
    (hθ : ‖exp (I * (θ : ℂ)) + 1‖ ≤ 1 / 8) :
    Tendsto (fun t : ℝ =>
      let z := spectralConeRay (t ^ 2) θ
      z * kapaevMixedPhysicalCauchy a ρ f z) atTop
      (𝓝 (kapaevMixedPhysicalCauchyCoefficient a ρ f)) := by
  let φ := fun t : ℝ => spectralConeRay (t ^ 2) θ
  let L := map φ atTop
  let : L.IsCountablyGenerated := inferInstanceAs ((map φ atTop).IsCountablyGenerated)
  have hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop := by
    unfold L φ
    rw [Filter.Tendsto, Filter.map_map]
    exact tendsto_norm_power_spectralRay θ
  have hNear : ∀ᶠ z in L, ‖z - (-(‖z‖ : ℂ))‖ ≤ ‖z‖ / 8 := by
    apply eventually_map.mpr
    apply Eventually.of_forall
    intro t
    change ‖spectralConeRay (t ^ 2) θ - (-(‖spectralConeRay (t ^ 2) θ‖ : ℂ))‖ ≤ _
    rw [spectralConeRay_norm (sq_nonneg t)]
    have hE : spectralConeRay (t ^ 2) θ - (-((t ^ 2 : ℝ) : ℂ)) =
        ((t ^ 2 : ℝ) : ℂ) * (exp (I * (θ : ℂ)) + 1) := by
      unfold spectralConeRay
      ring
    rw [hE, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hθ (sq_nonneg t)
  exact (tendsto_kapaevMixedPhysicalCauchy_coefficient_near_negative h f hInf hNear).comp
    (show Tendsto φ atTop L from le_rfl)

/-- The normalized analytic matrix associated to the original mixed density. -/
def kapaevMixedCorrectionMatrix (a ρ : ℝ) (f : KapaevMixedMatrixDensity) (z : ℂ) : Mat2 :=
  fun i j => (1 : Mat2) i j + kapaevMixedPhysicalCauchy a ρ (f i j) z

theorem kapaevMixedCorrectionMatrix_entry_analytic {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity) (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun z => kapaevMixedCorrectionMatrix a ρ f z i j)
      (kapaevMixedContour a ρ)ᶜ :=
  analyticOnNhd_const.add (kapaevMixedPhysicalCauchy_analytic h (f i j))

theorem tendsto_kapaevMixedCorrectionMatrix_entry_coefficient {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity) (i j : Fin 2) :
    Tendsto (fun x : ℝ => (-(x : ℂ)) *
      (kapaevMixedCorrectionMatrix a ρ f (-(x : ℂ)) i j - (1 : Mat2) i j)) atTop
      (𝓝 (kapaevMixedPhysicalCauchyCoefficient a ρ (f i j))) := by
  simpa only [kapaevMixedCorrectionMatrix, add_sub_cancel_left] using
    tendsto_kapaevMixedPhysicalCauchy_coefficient h (f i j)

theorem tendsto_kapaevMixedCorrectionMatrix_entry {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity) (i j : Fin 2) :
    Tendsto (fun x : ℝ => kapaevMixedCorrectionMatrix a ρ f (-(x : ℂ)) i j) atTop
      (𝓝 ((1 : Mat2) i j)) := by
  have hAbs : Tendsto (fun x : ℝ => ‖(-(x : ℂ))‖) atTop atTop :=
    tendsto_norm_kapaevNegativeInfinity.comp
      (show Tendsto (fun x : ℝ => -(x : ℂ)) atTop kapaevNegativeInfinity from le_rfl)
  have hInv : Tendsto (fun x : ℝ => (-(x : ℂ))⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hAbs
  have hc := tendsto_kapaevMixedPhysicalCauchy_coefficient h (f i j)
  have hh := hInv.mul hc
  rw [zero_mul] at hh
  have hZero : Tendsto (fun x : ℝ => kapaevMixedPhysicalCauchy a ρ (f i j) (-(x : ℂ)))
      atTop (𝓝 0) := hh.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hn : (-(x : ℂ)) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr (by linarith))
    simp only [← mul_assoc, inv_mul_cancel₀ hn, one_mul])
  simpa only [kapaevMixedCorrectionMatrix, add_zero] using tendsto_const_nhds.add hZero

/-- The unique original residual solution reconstructs an analytic matrix
with the original normalized coefficient on the negative axis. -/
theorem eventually_kapaevActualMixedAnalyticCorrection {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (σ : ℂ) (DPos DNeg : Mat2) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      ∃ hw : ∀ i j, KapaevMixedJumpBound (kapaevActualMixedResidualDensity h σ DPos DNeg i j) q,
        let w := kapaevActualMixedResidualDensity h σ DPos DNeg
        ∃! u : KapaevMixedMatrixDensity,
          u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw) ∧
          ‖u‖ ≤ kapaevMixedCauchyBound ρ * ‖w‖ /
            (1 - kapaevMixedCauchyBound ρ * (2 * (q : ℝ))) ∧
          let f := w + mulKapaevMixedMatrixJump u w hw
          ∀ i j : Fin 2,
            AnalyticOnNhd ℂ (fun z => kapaevMixedCorrectionMatrix a ρ f z i j)
              (kapaevMixedContour a ρ)ᶜ ∧
            Tendsto (fun x : ℝ => kapaevMixedCorrectionMatrix a ρ f (-(x : ℂ)) i j)
              atTop (𝓝 ((1 : Mat2) i j)) := by
  filter_upwards [eventually_actualMixedResidualDensity_small hρ hρ₁ σ DPos DNeg] with a ha
  obtain ⟨h, q, hSmall, hw⟩ := ha
  let w := kapaevActualMixedResidualDensity h σ DPos DNeg
  obtain ⟨u, hu, hUnique⟩ := existsUnique_kapaevMixedMatrixCorrection h w hw hSmall
  refine ⟨h, q, hw, u, ⟨hu.1, hu.2, ?_⟩, ?_⟩
  · exact fun i j => ⟨kapaevMixedCorrectionMatrix_entry_analytic h _ i j,
      tendsto_kapaevMixedCorrectionMatrix_entry h _ i j⟩
  · exact fun v hv => hUnique v ⟨hv.1, hv.2.1⟩

/-- The oriented coefficient also holds on any spectral ray separated from the four contour ends. -/
theorem tendsto_kapaevMixedPhysicalCauchy_direction_coefficient {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedDensity)
    (hSPos : exp (I * ((2 * Real.pi / 5 : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ)))
    (hSNeg : exp (I * ((-2 * Real.pi / 5 : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ)))
    (hEPos : kapaevAiryLeftHalfDirection 1 ^ 2 ≠ exp (I * (θ : ℂ)))
    (hENeg : kapaevAiryLeftHalfDirection (-1) ^ 2 ≠ exp (I * (θ : ℂ))) :
    Tendsto (fun r : ℝ =>
      spectralConeRay r θ * kapaevMixedPhysicalCauchy a ρ f (spectralConeRay r θ)) atTop
      (𝓝 (kapaevMixedPhysicalCauchyCoefficient a ρ f)) := by
  let ζ (r : ℝ) := spectralConeRay r θ
  let L := map ζ atTop
  let : L.IsCountablyGenerated := inferInstanceAs ((map ζ atTop).IsCountablyGenerated)
  have hN : (fun r : ℝ => ‖ζ r‖) =ᶠ[atTop] (id : ℝ → ℝ) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun r hr => spectralConeRay_norm hr θ
  have hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop := by
    unfold L
    rw [Filter.Tendsto, Filter.map_map]
    exact tendsto_id.congr' hN.symm
  have hC := tendsto_mul_offContourCauchyIntegral (measurable_kapaevMatchingCircle a ρ)
    (circleOrientedDensity_integrable a ρ f.1.1) hInf (d := 1 / 2) (by norm_num) (by
      apply eventually_map.mpr
      filter_upwards [hN, eventually_kapaevMatchingCircle_spectralRay_distance
        (θ := θ) h.positiveScale h.positiveRadius.le] with r hR hr
      exact .of_forall fun φ => by simpa only [hR, id_eq, ζ] using hr φ)
  have hE (ε : ℝ) (he : ε ^ 2 = 1) (hε : kapaevAiryLeftHalfDirection ε ^ 2 ≠ exp (I * (θ : ℂ)))
      (g : CauchyHalfRayL2) :
      Tendsto (fun z => z * offContourCauchyIntegral rayMeasure
        (fun s => kapaevAiryScaledLeftRay a ε (ρ + s)) (exteriorOrientedDensity a ε ρ g) z)
        L (𝓝 (-∫ s, exteriorOrientedDensity a ε ρ g s ∂rayMeasure)) := by
    obtain ⟨d, hd, hD⟩ := exists_kapaevExteriorRay_spectralRay_distance h.positiveScale he
      h.positiveRadius.le hε
    exact tendsto_mul_offContourCauchyIntegral (measurable_kapaevActualExteriorRay a ε ρ)
      (exteriorOrientedDensity_integrable h he g) hInf hd (by
        apply eventually_map.mpr
        filter_upwards [hN, hD] with r hR hr
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
        simpa only [hR, id_eq, ζ] using hr s (show 0 < s from hs).le)
  obtain ⟨d, hd, hD⟩ := exists_saddleContour_spectralRay_distance h.positiveScale hSPos hSNeg
  have hS := tendsto_mul_offContourCauchyIntegral (saddleContour_continuous a).measurable
    (saddleOrientedDensity_integrable h.large f.2) hInf hd (by
      apply eventually_map.mpr
      filter_upwards [hN, hD] with r hR hr
      exact .of_forall fun q => by simpa only [hR, id_eq, ζ] using hr q)
  have hLimit := hC.add ((((hE 1 (by norm_num) hEPos f.1.2.1).add
    (hE (-1) (by norm_num) hENeg f.1.2.2)).add hS).const_mul cauchyFactor⁻¹)
  have he : -(∫ φ, circleOrientedDensity a ρ f.1.1 φ ∂angularMeasure) + cauchyFactor⁻¹ *
      (-(∫ s, exteriorOrientedDensity a 1 ρ f.1.2.1 s ∂rayMeasure) +
       -(∫ s, exteriorOrientedDensity a (-1) ρ f.1.2.2 s ∂rayMeasure) +
       -(∫ q, saddleOrientedDensity a f.2 q)) = kapaevMixedPhysicalCauchyCoefficient a ρ f := by
    unfold kapaevMixedPhysicalCauchyCoefficient
    ring
  rw [he] at hLimit
  refine (hLimit.comp (show Tendsto ζ atTop L from le_rfl)).congr fun r => ?_
  simp only [Function.comp_def, kapaevMixedPhysicalCauchy, ζ]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
