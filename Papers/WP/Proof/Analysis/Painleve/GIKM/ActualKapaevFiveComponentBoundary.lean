import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailSelfTrace
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailCircleOperators
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailSaddleOperators
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailExteriorOperators

/-! The Cauchy boundary operator on all five pieces of the original straight contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open MeasureTheory Set PainleveCauchyActual

/-- The original saddle and turning contour, with the finite rightward segment. -/
abbrev KapaevFiveComponentDensity (ρ : ℝ) := KapaevMixedDensity × KapaevPositiveAiryTailL2 ρ

/-- Recover the unfactored contour density by restoring the original half phases. -/
def kapaevFiveComponentPhysicalDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevFiveComponentDensity ρ) : KapaevFiveComponentDensity ρ :=
  (kapaevMixedPhysicalDensity h f.1, kapaevPositiveTailPhysicalDensity h f.2)

private def positiveTailToFourComponents {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) : KapaevMixedDensity :=
  let p := extendPositiveTail ρ (kapaevPositiveTailPhysicalDensity h f)
  let C := kapaevPositiveTailCircleOperator h.positiveScale h.positiveRadius
  let E (ε : ℝ) (he : ε ^ 2 = 1) :=
    kapaevPositiveTailExteriorOperator h.positiveScale he h.positiveRadius
  ((cauchyFactor⁻¹ • C p, cauchyFactor⁻¹ • E 1 (by norm_num) p,
    cauchyFactor⁻¹ • E (-1) (by norm_num) p), cauchyFactor⁻¹ • kapaevPositiveTailSaddleOperator h f)

private def fourComponentsToPositiveTail {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) : KapaevPositiveAiryTailL2 ρ :=
  let g := kapaevMixedPhysicalDensity h f
  let C := kapaevCirclePositiveTailOperator h.positiveScale h.positiveRadius
  let E (ε : ℝ) (he : ε ^ 2 = 1) :=
    kapaevExteriorPositiveTailOperator h.positiveScale he h.positiveRadius
  restrictPositiveTail ρ (C g.1.1 +
      cauchyFactor⁻¹ • (E 1 (by norm_num) g.1.2.1 + E (-1) (by norm_num) g.1.2.2)) +
    cauchyFactor⁻¹ • kapaevSaddlePositiveTailOperator h f.2

/-- The simultaneous Cauchy traces on the circle, three straight segments or rays, and saddle. -/
def kapaevFiveComponentBoundary {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevFiveComponentDensity ρ) : KapaevFiveComponentDensity ρ :=
  let p := kapaevPositiveTailPhysicalDensity h f.2
  (kapaevMixedCauchyBoundary h upper f.1,
    if upper then upperRestrictedLineCauchyProjection measurableSet_Ioo p
      else lowerRestrictedLineCauchyProjection measurableSet_Ioo p) +
  (positiveTailToFourComponents h f.2, fourComponentsToPositiveTail h f.1)

theorem kapaevFiveComponentBoundary_jump {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevFiveComponentDensity ρ) :
    kapaevFiveComponentBoundary h true f - kapaevFiveComponentBoundary h false f =
      kapaevFiveComponentPhysicalDensity h f := by
  simp only [kapaevFiveComponentBoundary, kapaevFiveComponentPhysicalDensity,
    ite_true, Bool.false_eq_true, ite_false, add_sub_add_right_eq_sub, Prod.mk_sub_mk,
    kapaevMixedCauchyBoundary_jump, upper_sub_lowerRestrictedLineCauchyProjection]

theorem kapaevFiveComponentBoundary_sub {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevFiveComponentDensity ρ) :
    kapaevFiveComponentBoundary h false (f - g) =
      kapaevFiveComponentBoundary h false f - kapaevFiveComponentBoundary h false g := by
  have hp (x y : KapaevPositiveAiryTailL2 ρ) :
      positiveTailToFourComponents h (x - y) =
        positiveTailToFourComponents h x - positiveTailToFourComponents h y := by
    simp only [positiveTailToFourComponents, kapaevPositiveTailPhysicalDensity_sub,
      map_sub, smul_sub, Prod.mk_sub_mk]
  have hm (x y : KapaevMixedDensity) :
      fourComponentsToPositiveTail h (x - y) =
        fourComponentsToPositiveTail h x - fourComponentsToPositiveTail h y := by
    simp only [fourComponentsToPositiveTail, kapaevMixedPhysicalDensity_sub, Prod.fst_sub,
      Prod.snd_sub, map_sub, smul_sub, smul_add, map_add, map_smul]
    abel
  simp only [kapaevFiveComponentBoundary, Bool.false_eq_true, ite_false, Prod.fst_sub, Prod.snd_sub,
    kapaevMixedCauchyBoundary_sub, kapaevPositiveTailPhysicalDensity_sub, hp, hm,
    lowerRestrictedLineCauchyProjection_sub, ← Prod.mk_sub_mk]
  abel

/-- A large-parameter-independent bound for the full five-component lower trace. -/
def kapaevFiveComponentBound (ρ : ℝ) : ℝ :=
  kapaevMixedCauchyBound ρ + 1 + circleExteriorBound ρ +
    ‖cauchyFactor⁻¹‖ * (exteriorCircleBound ρ + 6460 * Real.pi)

lemma kapaevFiveComponentBound_nonneg {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ kapaevFiveComponentBound ρ := by
  have hM := kapaevMixedCauchyBound_nonneg hρ
  unfold kapaevFiveComponentBound
  positivity

private lemma le_of_opNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) (x : E) {C N : ℝ}
    (hC : ‖T‖ ≤ C) (hN : ‖x‖ ≤ N) : ‖T x‖ ≤ C * N :=
  (T.le_opNorm x).trans (mul_le_mul hC hN (norm_nonneg _) ((norm_nonneg _).trans hC))

private lemma norm_positiveTailToFourComponents_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    ‖positiveTailToFourComponents h f‖ ≤
      (‖cauchyFactor⁻¹‖ * (exteriorCircleBound ρ + 4 * Real.pi)) * ‖f‖ := by
  let C := exteriorCircleBound ρ
  let k := ‖cauchyFactor⁻¹‖
  have hC : 0 ≤ C := by dsimp only [C]; have := h.positiveRadius; positivity
  have hh : 0 ≤ 4 * Real.pi := by positivity
  let p := extendPositiveTail ρ (kapaevPositiveTailPhysicalDensity h f)
  have hP : ‖p‖ ≤ ‖f‖ := by
    simpa only [one_mul] using le_of_opNorm_le (extendPositiveTail ρ) _
      (norm_extendPositiveTail_le ρ) (norm_kapaevPositiveTailPhysicalDensity_le h f)
  have hE (ε : ℝ) (he : ε ^ 2 = 1) :
      ‖kapaevPositiveTailExteriorOperator h.positiveScale he h.positiveRadius p‖ ≤
        (2 * Real.pi) * ‖f‖ :=
    le_of_opNorm_le _ _ (norm_kapaevPositiveTailExteriorOperator_le h.positiveScale he
      h.positiveRadius) hP
  have hC' : ‖kapaevPositiveTailCircleOperator h.positiveScale h.positiveRadius p‖ ≤ C * ‖f‖ :=
    le_of_opNorm_le _ _ (norm_kapaevPositiveTailCircleOperator_le h.positiveScale h.positiveRadius) hP
  have hS := le_of_opNorm_le _ f (norm_kapaevPositiveTailSaddleOperator_le h) le_rfl
  have hM (r : ℝ) (hr : r ≤ C + 4 * Real.pi) :
      k * (r * ‖f‖) ≤ (k * (C + 4 * Real.pi)) * ‖f‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (norm_nonneg _)
  unfold positiveTailToFourComponents
  dsimp only
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hC' (norm_nonneg _)).trans (hM _ (le_add_of_nonneg_right hh))
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hE _ _) (norm_nonneg _)).trans (hM _ (by linarith only [hC, hh]))
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hE _ _) (norm_nonneg _)).trans (hM _ (by linarith only [hC, hh]))
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hS (norm_nonneg _)).trans (hM _ (le_add_of_nonneg_left hC))

private lemma norm_fourComponentsToPositiveTail_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    ‖fourComponentsToPositiveTail h f‖ ≤
      (circleExteriorBound ρ + ‖cauchyFactor⁻¹‖ * (6452 * Real.pi)) * ‖f‖ := by
  let g := kapaevMixedPhysicalDensity h f
  let k := ‖cauchyFactor⁻¹‖
  let C := kapaevCirclePositiveTailOperator h.positiveScale h.positiveRadius
  let E (ε : ℝ) (he : ε ^ 2 = 1) :=
    kapaevExteriorPositiveTailOperator h.positiveScale he h.positiveRadius
  let S := kapaevSaddlePositiveTailOperator h
  let p := C g.1.1 + cauchyFactor⁻¹ • (E 1 (by norm_num) g.1.2.1 + E (-1) (by norm_num) g.1.2.2)
  have hg : ‖g‖ ≤ ‖f‖ := norm_kapaevMixedPhysicalDensity_le h f
  have hC := le_of_opNorm_le C g.1.1
    (norm_kapaevCirclePositiveTailOperator_le h.positiveScale h.positiveRadius)
    ((norm_fst_le g.1).trans ((norm_fst_le g).trans hg))
  have hE (ε : ℝ) (he : ε ^ 2 = 1) (x : CauchyHalfRayL2) (hx : ‖x‖ ≤ ‖f‖) :
      ‖E ε he x‖ ≤ (2 * Real.pi) * ‖f‖ :=
    le_of_opNorm_le _ _ (norm_kapaevExteriorPositiveTailOperator_le h.positiveScale he
      h.positiveRadius) hx
  have hp : ‖p‖ ≤ (circleExteriorBound ρ + k * (4 * Real.pi)) * ‖f‖ := by
    change ‖C g.1.1 + cauchyFactor⁻¹ • _‖ ≤ _
    have hPos := hE 1 (by norm_num) g.1.2.1
      ((norm_fst_le g.1.2).trans ((norm_snd_le g.1).trans ((norm_fst_le g).trans hg)))
    have hNeg := hE (-1) (by norm_num) g.1.2.2
      ((norm_snd_le g.1.2).trans ((norm_snd_le g.1).trans ((norm_fst_le g).trans hg)))
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact (add_le_add hC (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hPos hNeg))
      (norm_nonneg _))).trans_eq (by dsimp only [k]; ring)
  have hS := le_of_opNorm_le S f.2 (norm_kapaevSaddlePositiveTailOperator_le h) (norm_snd_le f)
  change ‖restrictPositiveTail ρ p + cauchyFactor⁻¹ • S f.2‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  have hR : ‖restrictPositiveTail ρ p‖ ≤ ‖p‖ := by
    simpa only [one_mul] using le_of_opNorm_le (restrictPositiveTail ρ) p
      (norm_restrictPositiveTail_le ρ) le_rfl
  exact (add_le_add (hR.trans hp) (mul_le_mul_of_nonneg_left hS (norm_nonneg _))).trans_eq (by
    dsimp only [k]; ring)

theorem norm_kapaevFiveComponentBoundary_lower_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevFiveComponentDensity ρ) :
    ‖kapaevFiveComponentBoundary h false f‖ ≤ kapaevFiveComponentBound ρ * ‖f‖ := by
  let M := kapaevMixedCauchyBound ρ
  let C := circleExteriorBound ρ
  let E := exteriorCircleBound ρ
  let k := ‖cauchyFactor⁻¹‖
  have hM : 0 ≤ M := kapaevMixedCauchyBound_nonneg h.positiveRadius
  have hρ := h.positiveRadius
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hk : 0 ≤ k := norm_nonneg _
  have hOld := (norm_kapaevMixedCauchyBoundary_lower_le h f.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le f) hM)
  have hTail := ((norm_lowerRestrictedLineCauchyProjection_le measurableSet_Ioo _).trans
    (norm_kapaevPositiveTailPhysicalDensity_le h f.2)).trans (norm_snd_le f)
  have hToOld := (norm_positiveTailToFourComponents_le h f.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le f) (by positivity))
  have hToTail := (norm_fourComponentsToPositiveTail_le h f.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le f) (by positivity))
  change ‖(kapaevMixedCauchyBoundary h false f.1 + positiveTailToFourComponents h f.2,
    lowerRestrictedLineCauchyProjection measurableSet_Ioo (kapaevPositiveTailPhysicalDensity h f.2) +
      fourComponentsToPositiveTail h f.1)‖ ≤ _
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · apply (norm_add_le _ _).trans ((add_le_add hOld hToOld).trans ?_)
    change M * ‖f‖ + (k * (E + 4 * Real.pi)) * ‖f‖ ≤ _
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change M + k * (E + 4 * Real.pi) ≤ M + 1 + C + k * (E + 6460 * Real.pi)
    nlinarith only [hC, mul_nonneg hk Real.pi_pos.le]
  · apply (norm_add_le _ _).trans ((add_le_add hTail hToTail).trans ?_)
    change ‖f‖ + (C + k * (6452 * Real.pi)) * ‖f‖ ≤ _
    nth_rewrite 1 [← one_mul ‖f‖]
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change 1 + (C + k * (6452 * Real.pi)) ≤ M + 1 + C + k * (E + 6460 * Real.pi)
    nlinarith only [hM, mul_nonneg hk hE, mul_nonneg hk Real.pi_pos.le]

/-- The full contour bound for data supported exclusively on the physical saddle. -/
def kapaevFiveComponentSaddleOnlyBound : ℝ :=
  kapaevMixedSaddleOnlyBound + ‖cauchyFactor⁻¹‖ * (6448 * Real.pi)

lemma kapaevFiveComponentSaddleOnlyBound_nonneg : 0 ≤ kapaevFiveComponentSaddleOnlyBound := by
  unfold kapaevFiveComponentSaddleOnlyBound
  exact add_nonneg kapaevMixedSaddleOnlyBound_nonneg (by positivity)

theorem norm_kapaevFiveComponentBoundary_saddleOnly_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖kapaevFiveComponentBoundary h false (((0, 0, 0), f), 0)‖ ≤
      kapaevFiveComponentSaddleOnlyBound * (Real.exp (-(24 / 5 : ℝ) * saddleScale a) * ‖f‖) := by
  let g : KapaevMixedDensity := ((0, 0, 0), f)
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  have hPosZero : kapaevPositiveTailPhysicalDensity h 0 = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [norm_zero] using norm_kapaevPositiveTailPhysicalDensity_le h 0
  have hToOldZero : positiveTailToFourComponents h 0 = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [norm_zero, mul_zero] using norm_positiveTailToFourComponents_le h 0
  have hProjZero : lowerRestrictedLineCauchyProjection measurableSet_Ioo (0 :
      KapaevPositiveAiryTailL2 ρ) = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [norm_zero] using norm_lowerRestrictedLineCauchyProjection_le measurableSet_Ioo
      (0 : KapaevPositiveAiryTailL2 ρ)
  have hP : (kapaevMixedPhysicalDensity h g).1 = 0 :=
    kapaevMixedPhysicalDensity_saddleOnly_turning_eq_zero h f
  have hNew : fourComponentsToPositiveTail h g = cauchyFactor⁻¹ • kapaevSaddlePositiveTailOperator h f := by
    simp only [fourComponentsToPositiveTail, hP, Prod.fst_zero, Prod.snd_zero, map_zero,
      add_zero, smul_zero, zero_add, g]
  change ‖(kapaevMixedCauchyBoundary h false g + positiveTailToFourComponents h 0,
    lowerRestrictedLineCauchyProjection measurableSet_Ioo (kapaevPositiveTailPhysicalDensity h 0) +
      fourComponentsToPositiveTail h g)‖ ≤ _
  rw [hToOldZero, hPosZero, hProjZero, hNew, add_zero, zero_add]
  have hOld := norm_kapaevMixedCauchyBoundary_saddleOnly_le h f
  have hNewBound := le_of_opNorm_le _ f (norm_kapaevSaddlePositiveTailOperator_gaussian_le h) le_rfl
  have hK := norm_nonneg (cauchyFactor⁻¹)
  have hO := kapaevMixedSaddleOnlyBound_nonneg
  have hN : 0 ≤ E * ‖f‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine norm_prod_le_iff.mpr ⟨hOld.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hN
  · rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left hNewBound hK).trans ?_
    change ‖cauchyFactor⁻¹‖ * ((6448 * Real.pi * E) * ‖f‖) ≤ _
    rw [show ‖cauchyFactor⁻¹‖ * ((6448 * Real.pi * E) * ‖f‖) =
        (‖cauchyFactor⁻¹‖ * (6448 * Real.pi)) * (E * ‖f‖) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hO) hN

end WP.Analysis.PainleveKapaevSaddleActual
