import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailParameterMaps
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveSaddleCrossKernels
import Papers.WP.Proof.Analysis.Painleve.GIKM.CarlemanDominatedKernel

/-! The bounded Cauchy operators at the original saddle and positive segment junction. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open MeasureTheory Set Filter PainleveKapaevActual PainleveCauchyActual
open scoped ENNReal

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
private abbrev SaddleL2 : Type := Lp ℂ 2 (volume : Measure ℝ)

private lemma measurable_kapaevPositiveTailToSaddleKernel (a ρ ε : ℝ) :
    Measurable (kapaevPositiveTailToSaddleKernel a ρ ε) := by
  have hC := (saddleContour_continuous a).measurable
  unfold kapaevPositiveTailToSaddleKernel kapaevPositiveAiryTailHalfPhase kapaevG
    kapaevPositiveAiryTailPoint
  apply Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
  · fun_prop
  · exact measurable_const

private lemma measurable_kapaevSaddleToPositiveTailKernel (a ρ ε : ℝ) :
    Measurable (kapaevSaddleToPositiveTailKernel a ρ ε) := by
  have hC := (saddleContour_continuous a).measurable
  have hD := (continuous_saddleContourDeriv a).measurable
  unfold kapaevSaddleToPositiveTailKernel kapaevPositiveAiryTailPoint kapaevSaddleHalfPhase kapaevG
  apply Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
  · fun_prop
  · exact measurable_const

/-- The original positive segment source at one sign of the saddle parameter. -/
def kapaevPositiveTailSaddleHalfOperator {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : |ε| = 1) : CauchyHalfRayL2 →L[ℂ] CauchyHalfRayL2 :=
  carlemanDominatedKernelCLM (measurable_kapaevPositiveTailToSaddleKernel a ρ ε) (by norm_num)
    fun _ _ hq ht => norm_kapaevPositiveTailToSaddleKernel_le h he hq ht

/-- A source on one half of the original saddle read at distance from the positive endpoint. -/
def kapaevSaddleHalfPositiveTailOperator {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : |ε| = 1) : CauchyHalfRayL2 →L[ℂ] CauchyHalfRayL2 :=
  carlemanDominatedKernelCLM (measurable_kapaevSaddleToPositiveTailKernel a ρ ε) (by norm_num)
    fun _ _ ht hq => norm_kapaevSaddleToPositiveTailKernel_le h he ht hq

theorem kapaevPositiveTailSaddleHalfOperator_ae {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : |ε| = 1) (f : CauchyHalfRayL2) :
    (kapaevPositiveTailSaddleHalfOperator h he f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun q => ∫ t, kapaevPositiveTailToSaddleKernel a ρ ε (q, t) * f t ∂rayMeasure :=
  carlemanDominatedKernelCLM_ae _ _ _ f

theorem kapaevSaddleHalfPositiveTailOperator_ae {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : |ε| = 1) (f : CauchyHalfRayL2) :
    (kapaevSaddleHalfPositiveTailOperator h he f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun t => ∫ q, kapaevSaddleToPositiveTailKernel a ρ ε (t, q) * f q ∂rayMeasure :=
  carlemanDominatedKernelCLM_ae _ _ _ f

theorem norm_kapaevPositiveTailSaddleHalfOperator_le {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : |ε| = 1) : ‖kapaevPositiveTailSaddleHalfOperator h he‖ ≤ 2 * Real.pi :=
  norm_carlemanDominatedKernelCLM_le _ _ _

theorem norm_kapaevSaddleHalfPositiveTailOperator_le {a ρ ε : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : |ε| = 1) : ‖kapaevSaddleHalfPositiveTailOperator h he‖ ≤ 3224 * Real.pi :=
  norm_carlemanDominatedKernelCLM_le _ _ _

/-- The saddle source cross operator retains the exponential half phase. -/
theorem norm_kapaevSaddleHalfPositiveTailOperator_gaussian_le {a ρ ε : ℝ}
    (h : KapaevMixedContourScale a ρ) (he : |ε| = 1) :
    ‖kapaevSaddleHalfPositiveTailOperator h he‖ ≤
      (3224 * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) * Real.pi := by
  let K := kapaevSaddleToPositiveTailKernel a ρ ε
  let C := 3224 * Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK : Measurable K := measurable_kapaevSaddleToPositiveTailKernel a ρ ε
  have hB (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : ‖K (s, t)‖ ≤ C / (s + t) :=
    norm_kapaevSaddleToPositiveTailKernel_gaussian_le h he hs ht
  let T := carlemanDominatedKernelCLM hK hC hB
  have hEq : kapaevSaddleHalfPositiveTailOperator h he = T := by
    ext f : 1
    apply Lp.ext
    exact (kapaevSaddleHalfPositiveTailOperator_ae h he f).trans
      (carlemanDominatedKernelCLM_ae hK hC hB f).symm
  rw [hEq]
  exact norm_carlemanDominatedKernelCLM_le hK hC hB

/-- The positive segment contributes to both halves of the original saddle. -/
def kapaevPositiveTailSaddleOperator {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    KapaevPositiveAiryTailL2 ρ →L[ℂ] SaddleL2 :=
  let e := (extendPositiveTail ρ).comp (reversePositiveTail ρ).toContinuousLinearMap
  let pos := kapaevPositiveTailSaddleHalfOperator h (ε := 1) (by norm_num)
  let neg := kapaevPositiveTailSaddleHalfOperator h (ε := -1) (by norm_num)
  (extendSaddlePositive.comp (pos.comp e)) +
    reverseSaddle.toContinuousLinearMap.comp (extendSaddlePositive.comp (neg.comp e))

/-- Both halves of the original saddle contribute to the positive segment in its outward parameter. -/
def kapaevSaddlePositiveTailOperator {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    SaddleL2 →L[ℂ] KapaevPositiveAiryTailL2 ρ :=
  let r := (reversePositiveTail ρ).toContinuousLinearMap.comp (restrictPositiveTail ρ)
  let pos := kapaevSaddleHalfPositiveTailOperator h (ε := 1) (by norm_num)
  let neg := kapaevSaddleHalfPositiveTailOperator h (ε := -1) (by norm_num)
  r.comp (pos.comp restrictSaddlePositive +
    neg.comp (restrictSaddlePositive.comp reverseSaddle.toContinuousLinearMap))

private lemma norm_le_of_operatorBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) (x : E) {C : ℝ}
    (hC : ‖T‖ ≤ C) : ‖T x‖ ≤ C * ‖x‖ :=
  (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg x))

theorem norm_kapaevPositiveTailSaddleOperator_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    ‖kapaevPositiveTailSaddleOperator h‖ ≤ 4 * Real.pi := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  let g := extendPositiveTail ρ (reversePositiveTail ρ f)
  have hG : ‖g‖ ≤ ‖f‖ := by
    change ‖extendPositiveTail ρ (reversePositiveTail ρ f)‖ ≤ _
    simpa only [one_mul, LinearIsometry.norm_map] using
      norm_le_of_operatorBound (extendPositiveTail ρ) (reversePositiveTail ρ f)
        (norm_extendPositiveTail_le ρ)
  let p := kapaevPositiveTailSaddleHalfOperator h (ε := 1) (by norm_num) g
  let n := kapaevPositiveTailSaddleHalfOperator h (ε := -1) (by norm_num) g
  change ‖extendSaddlePositive p + reverseSaddle (extendSaddlePositive n)‖ ≤ _
  have hPos : ‖p‖ ≤ (2 * Real.pi) * ‖g‖ :=
    norm_le_of_operatorBound _ _ (norm_kapaevPositiveTailSaddleHalfOperator_le h (ε := 1)
      (by norm_num))
  have hNeg : ‖n‖ ≤ (2 * Real.pi) * ‖g‖ :=
    norm_le_of_operatorBound _ _ (norm_kapaevPositiveTailSaddleHalfOperator_le h (ε := -1)
      (by norm_num))
  have hE (x : CauchyHalfRayL2) : ‖extendSaddlePositive x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using
      norm_le_of_operatorBound extendSaddlePositive x norm_extendSaddlePositive_le
  calc
    _ ≤ ‖extendSaddlePositive p‖ + ‖reverseSaddle (extendSaddlePositive n)‖ := norm_add_le _ _
    _ ≤ ‖p‖ + ‖n‖ := by rw [LinearIsometry.norm_map]; exact add_le_add (hE _) (hE _)
    _ ≤ (2 * Real.pi) * ‖g‖ + (2 * Real.pi) * ‖g‖ := add_le_add hPos hNeg
    _ ≤ (4 * Real.pi) * ‖f‖ := by
      have hB := mul_le_mul_of_nonneg_left hG (show 0 ≤ 4 * Real.pi by positivity)
      linarith only [hB]

theorem norm_kapaevSaddlePositiveTailOperator_gaussian_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    ‖kapaevSaddlePositiveTailOperator h‖ ≤
      (6448 * Real.pi) * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by
  let C := (3224 * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) * Real.pi
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  let p := kapaevSaddleHalfPositiveTailOperator h (ε := 1) (by norm_num)
    (restrictSaddlePositive f)
  let n := kapaevSaddleHalfPositiveTailOperator h (ε := -1) (by norm_num)
    (restrictSaddlePositive (reverseSaddle f))
  change ‖reversePositiveTail ρ (restrictPositiveTail ρ (p + n))‖ ≤ _
  rw [LinearIsometry.norm_map]
  have hR (x : SaddleL2) : ‖restrictSaddlePositive x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using
      norm_le_of_operatorBound restrictSaddlePositive x norm_restrictSaddlePositive_le
  have hP : ‖p‖ ≤ C * ‖f‖ :=
    (norm_le_of_operatorBound _ _
      (norm_kapaevSaddleHalfPositiveTailOperator_gaussian_le h (ε := 1) (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (hR _) (by positivity))
  have hN : ‖n‖ ≤ C * ‖f‖ :=
    (norm_le_of_operatorBound _ _
      (norm_kapaevSaddleHalfPositiveTailOperator_gaussian_le h (ε := -1) (by norm_num))).trans
      (mul_le_mul_of_nonneg_left ((hR _).trans_eq (LinearIsometry.norm_map _ _)) (by positivity))
  calc
    _ ≤ ‖p + n‖ := by
      simpa only [one_mul] using
        norm_le_of_operatorBound (restrictPositiveTail ρ) _ (norm_restrictPositiveTail_le ρ)
    _ ≤ ‖p‖ + ‖n‖ := norm_add_le _ _
    _ ≤ C * ‖f‖ + C * ‖f‖ := add_le_add hP hN
    _ = _ := by dsimp only [C]; ring

theorem norm_kapaevSaddlePositiveTailOperator_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    ‖kapaevSaddlePositiveTailOperator h‖ ≤ 6448 * Real.pi := by
  have hE : Real.exp (-(24 / 5 : ℝ) * saddleScale a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [saddleScale_pos h.positiveScale])
  exact (norm_kapaevSaddlePositiveTailOperator_gaussian_le h).trans
    (mul_le_of_le_one_right (by positivity) hE)

end WP.Analysis.PainleveKapaevSaddleActual
