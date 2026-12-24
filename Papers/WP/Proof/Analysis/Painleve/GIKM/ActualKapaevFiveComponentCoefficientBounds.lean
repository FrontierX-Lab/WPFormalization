import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourL2IntegralBounds
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentDirectionalCoefficient
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleNorm

/-! Bounds for the oriented coefficient as a functional on the five original L² densities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory Set PainleveCauchyActual
open scoped ENNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
private abbrev SaddleL2 : Type := Lp ℂ 2 (volume : Measure ℝ)

private def circleWeight (a ρ : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ((a * ρ : ℝ) : ℂ) * fourier 1 θ

private def exteriorWeight (a ε ρ s : ℝ) : ℂ :=
  ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) * kapaevExteriorHalfPhase a ε (ρ + s)

private def saddleWeight (a q : ℝ) : ℂ :=
  saddleContourDeriv a q * kapaevSaddleHalfPhase a q

private def positiveWeight (a ρ s : ℝ) : ℂ :=
  (a : ℂ) * kapaevPositiveAiryTailHalfPhase a ρ s

private lemma circleWeight_memLp (a ρ : ℝ) : MemLp (circleWeight a ρ) 2 angularMeasure := by
  have hM : Measurable (circleWeight a ρ) :=
    measurable_const.mul (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  apply MemLp.of_bound hM.aestronglyMeasurable |a * ρ|
  exact .of_forall fun θ => by
    simp only [circleWeight, norm_mul, norm_real, Real.norm_eq_abs,
      fourier_apply, Circle.norm_coe, mul_one, abs_mul, le_refl]

private lemma exteriorWeight_memLp {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) : MemLp (exteriorWeight a ε ρ) 2 rayMeasure :=
  (kapaevExteriorHalfPhase_memLp h.large he h.positiveRadius h.physicalRadius).const_mul _

private lemma saddleWeight_memLp {a : ℝ} (ha : 1 ≤ a) :
    MemLp (saddleWeight a) 2 (volume : Measure ℝ) :=
  kapaevSaddleTangentHalfPhase_memLp ha

private lemma positiveWeight_memLp {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    MemLp (positiveWeight a ρ) 2 (kapaevPositiveAiryTailMeasure ρ) := by
  have hM : Measurable (positiveWeight a ρ) := by
    unfold positiveWeight kapaevPositiveAiryTailHalfPhase kapaevG kapaevPositiveAiryTailPoint
    fun_prop
  apply MemLp.of_bound hM.aestronglyMeasurable a
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := 0) (b := 3 - ρ))] with s hs
  rw [positiveWeight, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h.positiveScale]
  exact mul_le_of_le_one_right h.positiveScale.le (norm_kapaevPositiveAiryTailHalfPhase_le_one h hs)

private abbrev circleWeightL2 (a ρ : ℝ) := (circleWeight_memLp a ρ).toLp _
private abbrev exteriorWeightL2 {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ) (he : ε ^ 2 = 1) :=
  (exteriorWeight_memLp h he).toLp _
private abbrev saddleWeightL2 {a : ℝ} (ha : 1 ≤ a) := (saddleWeight_memLp ha).toLp _
private abbrev positiveWeightL2 {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :=
  (positiveWeight_memLp h).toLp _

private lemma integral_tangent_eq_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : MemLp g 2 μ) (f : Lp ℂ 2 μ) :
    (∫ t, g t * f t ∂μ) = ∫ t, hg.toLp g t * f t ∂μ :=
  integral_congr_ae (hg.coeFn_toLp.symm.mono fun t ht => congrArg (· * f t) ht)

private lemma kapaevFiveComponentCauchyCoefficient_weighted {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentDensity ρ) :
    kapaevFiveComponentCauchyCoefficient a ρ f =
      -(∫ θ, circleWeightL2 a ρ θ * f.1.1.1 θ ∂angularMeasure) -
        cauchyFactor⁻¹ * ((∫ s, exteriorWeightL2 h (ε := 1) (by norm_num) s * f.1.1.2.1 s
            ∂rayMeasure) +
          (∫ s, exteriorWeightL2 h (ε := -1) (by norm_num) s * f.1.1.2.2 s ∂rayMeasure) +
          (∫ q, saddleWeightL2 h.large q * f.1.2 q) +
          ∫ s, positiveWeightL2 h s * f.2 s ∂kapaevPositiveAiryTailMeasure ρ) := by
  change -(∫ θ, circleWeight a ρ θ * f.1.1.1 θ ∂angularMeasure) -
    cauchyFactor⁻¹ * ((∫ s, ((a : ℂ) * kapaevAiryLeftHalfDirection 1 ^ 2) *
        (kapaevExteriorHalfPhase a 1 (ρ + s) * f.1.1.2.1 s) ∂rayMeasure) +
      (∫ s, ((a : ℂ) * kapaevAiryLeftHalfDirection (-1) ^ 2) *
        (kapaevExteriorHalfPhase a (-1) (ρ + s) * f.1.1.2.2 s) ∂rayMeasure) +
      ∫ q, saddleWeight a q * f.1.2 q) +
    (-cauchyFactor⁻¹) * (∫ s, (a : ℂ) * (kapaevPositiveAiryTailHalfPhase a ρ s * f.2 s)
      ∂kapaevPositiveAiryTailMeasure ρ) = _
  have hExt (ε : ℝ) (p : CauchyHalfRayL2) :
      (∫ s, ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) *
        (kapaevExteriorHalfPhase a ε (ρ + s) * p s) ∂rayMeasure) =
      ∫ s, exteriorWeight a ε ρ s * p s ∂rayMeasure := by
    apply integral_congr_ae
    exact .of_forall fun s => (mul_assoc _ _ _).symm
  have hPos :
      (∫ s, (a : ℂ) * (kapaevPositiveAiryTailHalfPhase a ρ s * f.2 s)
        ∂kapaevPositiveAiryTailMeasure ρ) =
      ∫ s, positiveWeight a ρ s * f.2 s ∂kapaevPositiveAiryTailMeasure ρ := by
    apply integral_congr_ae
    exact .of_forall fun s => (mul_assoc _ _ _).symm
  rw [hExt 1, hExt (-1), hPos, integral_tangent_eq_L2 (circleWeight_memLp a ρ),
    integral_tangent_eq_L2 (exteriorWeight_memLp h (ε := 1) (by norm_num)),
    integral_tangent_eq_L2 (exteriorWeight_memLp h (ε := -1) (by norm_num)),
    integral_tangent_eq_L2 (saddleWeight_memLp h.large), integral_tangent_eq_L2 (positiveWeight_memLp h)]
  ring

/-- The sum of the physical tangent norms bounds the full first-coefficient functional. -/
def kapaevFiveComponentCoefficientBound {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) : ℝ :=
  ‖circleWeightL2 a ρ‖ + ‖cauchyFactor⁻¹‖ *
    (‖exteriorWeightL2 h (ε := 1) (by norm_num)‖ +
      ‖exteriorWeightL2 h (ε := -1) (by norm_num)‖ +
      ‖saddleWeightL2 h.large‖ + ‖positiveWeightL2 h‖)

theorem norm_kapaevFiveComponentCauchyCoefficient_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentDensity ρ) :
    ‖kapaevFiveComponentCauchyCoefficient a ρ f‖ ≤ kapaevFiveComponentCoefficientBound h * ‖f‖ := by
  let eP := exteriorWeightL2 h (ε := 1) (by norm_num)
  let eN := exteriorWeightL2 h (ε := -1) (by norm_num)
  let s := saddleWeightL2 h.large
  let p := positiveWeightL2 h
  have hF := norm_fst_le f
  have hT := (norm_fst_le f.1).trans hF
  have hE := (norm_snd_le f.1.1).trans hT
  have hC := (norm_integral_mul_contourLp_le (circleWeightL2 a ρ) f.1.1.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le f.1.1).trans hT) (norm_nonneg _))
  have hEP := (norm_integral_mul_contourLp_le eP f.1.1.2.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le f.1.1.2).trans hE) (norm_nonneg _))
  have hEN := (norm_integral_mul_contourLp_le eN f.1.1.2.2).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le f.1.1.2).trans hE) (norm_nonneg _))
  have hS := (norm_integral_mul_contourLp_le s f.1.2).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le f.1).trans hF) (norm_nonneg _))
  have hP := (norm_integral_mul_contourLp_le p f.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le f) (norm_nonneg _))
  rw [kapaevFiveComponentCauchyCoefficient_weighted h f]
  apply (norm_sub_le _ _).trans
  rw [norm_neg, norm_mul]
  have hSum := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hEP hEN)) hS)) hP)
  apply (add_le_add hC (mul_le_mul_of_nonneg_left hSum (norm_nonneg _))).trans_eq
  unfold kapaevFiveComponentCoefficientBound
  dsimp only [eP, eN, s, p]
  ring

private lemma weighted_integral_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w f g : Lp ℂ 2 μ) :
    (∫ t, w t * (f + g) t ∂μ) = (∫ t, w t * f t ∂μ) + ∫ t, w t * g t ∂μ := by
  have hf : Integrable (fun t => w t * f t) μ := (Lp.memLp w).integrable_mul (Lp.memLp f)
  have hg : Integrable (fun t => w t * g t) μ := (Lp.memLp w).integrable_mul (Lp.memLp g)
  calc
    (∫ t, w t * (f + g) t ∂μ) = ∫ t, (w t * f t + w t * g t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with t ht
      rw [ht, Pi.add_apply, mul_add]
    _ = (∫ t, w t * f t ∂μ) + ∫ t, w t * g t ∂μ := integral_add hf hg

private lemma weighted_integral_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w : Lp ℂ 2 μ) : (∫ t, w t * (0 : Lp ℂ 2 μ) t ∂μ) = 0 := by
  rw [← integral_zero X ℂ]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht
  rw [ht, Pi.zero_apply, mul_zero]

theorem kapaevFiveComponentCauchyCoefficient_add {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevFiveComponentDensity ρ) :
    kapaevFiveComponentCauchyCoefficient a ρ (f + g) =
      kapaevFiveComponentCauchyCoefficient a ρ f + kapaevFiveComponentCauchyCoefficient a ρ g := by
  rw [kapaevFiveComponentCauchyCoefficient_weighted h (f + g),
    kapaevFiveComponentCauchyCoefficient_weighted h f, kapaevFiveComponentCauchyCoefficient_weighted h g]
  simp only [Prod.fst_add, Prod.snd_add, weighted_integral_add]
  ring

theorem kapaevFiveComponentCauchyCoefficient_sub {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevFiveComponentDensity ρ) :
    kapaevFiveComponentCauchyCoefficient a ρ (f - g) =
      kapaevFiveComponentCauchyCoefficient a ρ f - kapaevFiveComponentCauchyCoefficient a ρ g := by
  apply eq_sub_of_add_eq
  rw [← kapaevFiveComponentCauchyCoefficient_add h, sub_add_cancel]

/-- A density supported on the original saddle gains the half phase in its coefficient. -/
theorem exists_norm_kapaevFiveComponentCauchyCoefficient_saddleOnly_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (f : SaddleL2),
      ‖kapaevFiveComponentCauchyCoefficient a ρ (((0, 0, 0), f), 0)‖ ≤
        K * Real.sqrt a * Real.exp (-(24 / 5 : ℝ) * saddleScale a) * ‖f‖ := by
  obtain ⟨K, hK, hBound⟩ := exists_norm_kapaevSaddleTangentHalfPhase_gaussian_le
  refine ⟨‖cauchyFactor⁻¹‖ * K, by positivity, ?_⟩
  intro a ρ h f
  rw [kapaevFiveComponentCauchyCoefficient_weighted h]
  change ‖-(∫ θ, circleWeightL2 a ρ θ * (0 : CircleCauchyL2) θ ∂angularMeasure) -
    cauchyFactor⁻¹ * ((∫ s, exteriorWeightL2 h (ε := 1) (by norm_num) s * (0 : CauchyHalfRayL2) s
        ∂rayMeasure) +
      (∫ s, exteriorWeightL2 h (ε := -1) (by norm_num) s * (0 : CauchyHalfRayL2) s ∂rayMeasure) +
      (∫ q, saddleWeightL2 h.large q * f q) +
      (∫ s, positiveWeightL2 h s * (0 : KapaevPositiveAiryTailL2 ρ) s
        ∂kapaevPositiveAiryTailMeasure ρ))‖ ≤ _
  simp only [weighted_integral_zero, neg_zero, zero_add, add_zero, zero_sub, norm_neg, norm_mul]
  calc
    _ ≤ ‖cauchyFactor⁻¹‖ * (‖saddleWeightL2 h.large‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_mul_contourLp_le _ _) (norm_nonneg _)
    _ ≤ ‖cauchyFactor⁻¹‖ * ((K * Real.sqrt a * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) *
        ‖f‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBound h.large) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

private lemma norm_toLp_le_real_smul {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} {g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * g x) : ‖hf.toLp f‖ ≤ c * lpNorm g 2 μ := by
  have hCg : MemLp (c • g) 2 μ := hg.const_smul c
  rw [Lp.norm_toLp]
  calc
    _ ≤ (eLpNorm (c • g) 2 μ).toReal := ENNReal.toReal_mono hCg.eLpNorm_ne_top
      (eLpNorm_mono_ae_real hf.aestronglyMeasurable h)
    _ = _ := by
      rw [toReal_eLpNorm, lpNorm_const_smul]
      simp [Real.norm_eq_abs, abs_of_nonneg hc]

private def exteriorCoefficientEnvelope (s : ℝ) : ℝ := Real.exp (-(2 / 5 : ℝ) * s)

private lemma exteriorCoefficientEnvelope_memLp : MemLp exteriorCoefficientEnvelope 2 rayMeasure := by
  have hM : Continuous exteriorCoefficientEnvelope := by
    unfold exteriorCoefficientEnvelope
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr
  have hSquare : (fun s : ℝ => ‖exteriorCoefficientEnvelope s‖ ^ (2 : ℕ)) =
      fun s : ℝ => Real.exp (-(4 / 5 : ℝ) * s) := by
    funext s
    rw [exteriorCoefficientEnvelope, Real.norm_of_nonneg (Real.exp_pos _).le, pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hSquare]
  exact integrableOn_exp_mul_Ioi (a := (-(4 / 5) : ℝ)) (by norm_num) 0

private lemma norm_exteriorWeightL2_le {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) :
    ‖exteriorWeightL2 h he‖ ≤
      a * ‖kapaevAiryLeftHalfDirection ε ^ 2‖ * lpNorm exteriorCoefficientEnvelope 2 rayMeasure := by
  apply norm_toLp_le_real_smul (exteriorWeight_memLp h he) exteriorCoefficientEnvelope_memLp
    (by positivity [h.positiveScale])
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  have hMul : a * ρ ≤ a * (ρ + s) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs₀.le) h.positiveScale.le
  have hRadius : s ≤ a * (ρ + s) := calc
    _ ≤ a * s := le_mul_of_one_le_left hs₀.le h.large
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.positiveRadius.le) h.positiveScale.le
  have hDecay : ‖kapaevExteriorHalfPhase a ε (ρ + s)‖ ≤ exteriorCoefficientEnvelope s := calc
    _ ≤ Real.exp (-4 * a) * Real.exp (-(2 / 5 : ℝ) * (a * (ρ + s))) :=
      norm_kapaevExteriorHalfPhase_le h.positiveScale he (by positivity [h.positiveRadius])
        (h.physicalRadius.trans hMul)
    _ ≤ 1 * Real.exp (-(2 / 5 : ℝ) * s) := mul_le_mul
      (Real.exp_le_one_iff.mpr (by linarith [h.positiveScale]))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
    _ = _ := one_mul _
  rw [exteriorWeight, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h.positiveScale]
  exact mul_le_mul_of_nonneg_left hDecay (by positivity [h.positiveScale])

/-- The norm of the full physical coefficient grows at most linearly with the scale. -/
theorem exists_kapaevFiveComponentCoefficientBound_le (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {a : ℝ} (h : KapaevMixedContourScale a ρ),
      kapaevFiveComponentCoefficientBound h ≤ M * a := by
  obtain ⟨K, hK, hS⟩ := exists_norm_kapaevSaddleTangentHalfPhase_gaussian_le
  let Bc : ℝ := measureUnivNNReal angularMeasure ^ ((2 : ℝ≥0∞).toReal)⁻¹
  let Bp : ℝ := measureUnivNNReal (kapaevPositiveAiryTailMeasure ρ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  let Be (ε : ℝ) := ‖kapaevAiryLeftHalfDirection ε ^ 2‖ * lpNorm exteriorCoefficientEnvelope 2 rayMeasure
  have hBc : 0 ≤ Bc := by dsimp only [Bc]; positivity
  have hBp : 0 ≤ Bp := by dsimp only [Bp]; positivity
  have hBe (ε : ℝ) : 0 ≤ Be ε := mul_nonneg (norm_nonneg _) lpNorm_nonneg
  refine ⟨Bc * ρ + ‖cauchyFactor⁻¹‖ * (Be 1 + Be (-1) + K + Bp),
    by positivity [hBe 1, hBe (-1)], ?_⟩
  intro a h
  have hC : ‖circleWeightL2 a ρ‖ ≤ Bc * (a * ρ) := by
    apply Lp.norm_le_of_ae_bound (by positivity [h.positiveScale])
    filter_upwards [(circleWeight_memLp a ρ).coeFn_toLp] with θ hθ
    change ‖(circleWeight_memLp a ρ).toLp _ θ‖ ≤ a * ρ
    rw [hθ, circleWeight, norm_mul, norm_real, Real.norm_eq_abs,
      fourier_apply, Circle.norm_coe, mul_one, abs_of_pos (mul_pos h.positiveScale hρ)]
  have hP : ‖positiveWeightL2 h‖ ≤ Bp * a := by
    apply Lp.norm_le_of_ae_bound h.positiveScale.le
    filter_upwards [(positiveWeight_memLp h).coeFn_toLp,
      ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioo (a := 0) (b := 3 - ρ))] with s hs hsPos
    change ‖(positiveWeight_memLp h).toLp _ s‖ ≤ a
    rw [hs, positiveWeight, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h.positiveScale]
    exact mul_le_of_le_one_right h.positiveScale.le (norm_kapaevPositiveAiryTailHalfPhase_le_one h hsPos)
  have hS' : ‖saddleWeightL2 h.large‖ ≤ K * a := by
    have hs : Real.sqrt a ≤ a := (sq_le_sq₀ (Real.sqrt_nonneg _) h.positiveScale.le).mp (by
      rw [Real.sq_sqrt h.positiveScale.le]
      nlinarith only [mul_nonneg h.positiveScale.le (sub_nonneg.mpr h.large)])
    have hE : Real.exp (-(24 / 5 : ℝ) * saddleScale a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [saddleScale_pos h.positiveScale])
    exact (hS h.large).trans ((mul_le_of_le_one_right (by positivity : 0 ≤ K * Real.sqrt a) hE).trans
      (mul_le_mul_of_nonneg_left hs hK))
  have hEP : ‖exteriorWeightL2 h (ε := 1) (by norm_num)‖ ≤ a * Be 1 :=
    (norm_exteriorWeightL2_le h (by norm_num)).trans_eq (by dsimp only [Be]; ring)
  have hEN : ‖exteriorWeightL2 h (ε := -1) (by norm_num)‖ ≤ a * Be (-1) :=
    (norm_exteriorWeightL2_le h (by norm_num)).trans_eq (by dsimp only [Be]; ring)
  unfold kapaevFiveComponentCoefficientBound
  exact (add_le_add hC (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hEP hEN) hS') hP) (norm_nonneg _))).trans_eq (by ring)

end WP.Analysis.PainleveKapaevSaddleActual
