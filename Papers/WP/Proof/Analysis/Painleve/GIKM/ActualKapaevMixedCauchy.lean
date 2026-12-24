import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevHalfPhaseCross
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevTurningCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleSaddleOperators
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourBoundaryLinearity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourMatrixDensity

/-! The simultaneous boundary operation on the original saddle, circle and two exterior rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open MeasureTheory Set PainleveCauchyActual
open scoped NNReal ENNReal

private abbrev SaddleL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- Parameter range in which the original physical matching circle and exterior tails are used. -/
structure KapaevMixedContourScale (a ρ : ℝ) : Prop where
  large : 1 ≤ a
  positiveRadius : 0 < ρ
  radiusLeOne : ρ ≤ 1
  physicalRadius : 1 ≤ a * ρ

lemma KapaevMixedContourScale.positiveScale {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    0 < a := zero_lt_one.trans_le h.large

private lemma KapaevMixedContourScale.radius_le_scale {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    a * ρ ≤ a := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le

/-- The original turning density together with the same full saddle density. -/
abbrev KapaevMixedDensity := KapaevTurningDensity × SaddleL2

private def kapaevExteriorHalfMul {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ) (he : ε ^ 2 = 1)
    (f : CauchyHalfRayL2) : CauchyHalfRayL2 :=
  mulContourDensity (q := 1) f
    (kapaevExteriorHalfPhaseDensity h.large he h.positiveRadius h.physicalRadius)
    (by simpa using
      norm_kapaevExteriorHalfPhaseDensity_le_one h.large he h.positiveRadius h.physicalRadius)

private def kapaevSaddleHalfMul {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : SaddleL2) : SaddleL2 :=
  mulContourDensity (q := 1) f (kapaevSaddleHalfPhaseDensity h.positiveScale)
    (by simpa using norm_kapaevSaddleHalfPhaseDensity_le_one h.positiveScale)

/-- Recover the physical density by restoring the original phase on each unbounded component. -/
def kapaevMixedPhysicalDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) : KapaevMixedDensity :=
  ((f.1.1, kapaevExteriorHalfMul h (ε := 1) (by norm_num) f.1.2.1,
    kapaevExteriorHalfMul h (ε := -1) (by norm_num) f.1.2.2), kapaevSaddleHalfMul h f.2)

theorem kapaevMixedPhysicalDensity_sub {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevMixedDensity) :
    kapaevMixedPhysicalDensity h (f - g) =
      kapaevMixedPhysicalDensity h f - kapaevMixedPhysicalDensity h g := by
  simp only [kapaevMixedPhysicalDensity, kapaevExteriorHalfMul, kapaevSaddleHalfMul, Prod.fst_sub,
    Prod.snd_sub, mulContourDensity_sub, Prod.mk_sub_mk]

private def kapaevMixedCross {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevMixedDensity) : KapaevMixedDensity :=
  let sc := kapaevSaddleCircleOperator h.positiveScale
    (mul_nonneg h.positiveScale.le h.positiveRadius.le) h.radius_le_scale
  let cs := kapaevCircleSaddleOperator h.positiveScale
    (mul_nonneg h.positiveScale.le h.positiveRadius.le) h.radius_le_scale
  let srPos := kapaevSaddleExteriorHalfOperator h.large (ε := 1) (by norm_num)
    h.positiveRadius
  let srNeg := kapaevSaddleExteriorHalfOperator h.large (ε := -1) (by norm_num)
    h.positiveRadius
  let rsPos := kapaevExteriorSaddleHalfOperator h.positiveScale (ε := 1) (by norm_num)
    h.positiveRadius h.physicalRadius
  let rsNeg := kapaevExteriorSaddleHalfOperator h.positiveScale (ε := -1) (by norm_num)
    h.positiveRadius h.physicalRadius
  ((cauchyFactor⁻¹ • sc g.2, cauchyFactor⁻¹ • srPos f.2, cauchyFactor⁻¹ • srNeg f.2),
    cs g.1.1 + cauchyFactor⁻¹ • (rsPos f.1.2.1 + rsNeg f.1.2.2))

/-- Cauchy boundary values on every original physical contour component. -/
def kapaevMixedCauchyBoundary {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (upper : Bool)
    (f : KapaevMixedDensity) : KapaevMixedDensity :=
  let g := kapaevMixedPhysicalDensity h f
  (kapaevTurningCauchyBoundary h.positiveScale h.positiveRadius upper g.1,
    if upper then upperSaddleCauchyBoundary h.positiveScale g.2
      else lowerSaddleCauchyBoundary h.positiveScale g.2) + kapaevMixedCross h f g

/-- The complete mixed contour has the literal Cauchy jump on its physical densities. -/
theorem kapaevMixedCauchyBoundary_jump {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    kapaevMixedCauchyBoundary h true f - kapaevMixedCauchyBoundary h false f =
      kapaevMixedPhysicalDensity h f := by
  simp only [kapaevMixedCauchyBoundary, ite_true, Bool.false_eq_true, ite_false,
    add_sub_add_right_eq_sub, Prod.mk_sub_mk, kapaevTurningCauchyBoundary_jump,
    upper_sub_lowerSaddleCauchyBoundary, Prod.mk.eta]

/-- The lower mixed boundary operator preserves differences of the original density data. -/
theorem kapaevMixedCauchyBoundary_sub {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevMixedDensity) :
    kapaevMixedCauchyBoundary h false (f - g) =
      kapaevMixedCauchyBoundary h false f - kapaevMixedCauchyBoundary h false g := by
  simp only [kapaevMixedCauchyBoundary, kapaevMixedPhysicalDensity_sub, Bool.false_eq_true,
    ite_false, Prod.fst_sub, Prod.snd_sub, kapaevTurningCauchyBoundary_sub,
    lowerSaddleCauchyBoundary_sub,
    kapaevMixedCross, map_sub, smul_sub, smul_add, Prod.mk_sub_mk, Prod.mk_add_mk]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  all_goals
    simp [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    abel

private lemma norm_kapaevExteriorHalfMul_le {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) : ‖kapaevExteriorHalfMul h he f‖ ≤ ‖f‖ := by
  unfold kapaevExteriorHalfMul
  simpa only [NNReal.coe_one, one_mul] using norm_mulContourDensity_le (q := 1) f
    (kapaevExteriorHalfPhaseDensity h.large he h.positiveRadius h.physicalRadius)
    (by simpa using
      norm_kapaevExteriorHalfPhaseDensity_le_one h.large he h.positiveRadius h.physicalRadius)

private lemma norm_kapaevSaddleHalfMul_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : SaddleL2) : ‖kapaevSaddleHalfMul h f‖ ≤ ‖f‖ := by
  unfold kapaevSaddleHalfMul
  simpa only [NNReal.coe_one, one_mul] using norm_mulContourDensity_le (q := 1) f
    (kapaevSaddleHalfPhaseDensity h.positiveScale)
    (by simpa using norm_kapaevSaddleHalfPhaseDensity_le_one h.positiveScale)

/-- Restoring the original physical phases does not enlarge the L² density. -/
theorem norm_kapaevMixedPhysicalDensity_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) : ‖kapaevMixedPhysicalDensity h f‖ ≤ ‖f‖ := by
  have hT := norm_fst_le f
  have hR := (norm_snd_le f.1).trans hT
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · exact (norm_fst_le f.1).trans hT
  · exact (norm_kapaevExteriorHalfMul_le h (ε := 1) (by norm_num) f.1.2.1).trans
      ((norm_fst_le f.1.2).trans hR)
  · exact (norm_kapaevExteriorHalfMul_le h (ε := -1) (by norm_num) f.1.2.2).trans
      ((norm_snd_le f.1.2).trans hR)
  · exact (norm_kapaevSaddleHalfMul_le h f.2).trans (norm_snd_le f)

private abbrev uniformSaddleExteriorHalfBound := 2 * (720 : ℝ) * Real.pi

/-- The scale-independent constant for the boundary estimate on a saddle-only density. -/
abbrev kapaevMixedSaddleOnlyBound : ℝ :=
  ‖cauchyFactor⁻¹‖ * (kapaevSaddleCircleUniformBound + uniformSaddleExteriorHalfBound) +
    (1 + 1600 / 3)

lemma kapaevMixedSaddleOnlyBound_nonneg : 0 ≤ kapaevMixedSaddleOnlyBound := by
  unfold kapaevMixedSaddleOnlyBound
  have hC : 0 ≤ kapaevSaddleCircleUniformBound := ENNReal.toReal_nonneg
  have hE : 0 ≤ uniformSaddleExteriorHalfBound := by positivity
  positivity
private abbrev uniformExteriorSaddleHalfBound := 2 * (4 : ℝ) * Real.pi

private def kapaevMixedCrossBound : ℝ :=
  kapaevCircleSaddleUniformBound + ‖cauchyFactor⁻¹‖ *
    (kapaevSaddleCircleUniformBound + uniformSaddleExteriorHalfBound +
      2 * uniformExteriorSaddleHalfBound)

/-- A scale-independent norm bound for the complete mixed Cauchy boundary operation. -/
def kapaevMixedCauchyBound (ρ : ℝ) : ℝ :=
  kapaevTurningCauchyBound ρ + (1 + 1600 / 3) + kapaevMixedCrossBound

lemma kapaevMixedCauchyBound_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ kapaevMixedCauchyBound ρ := by
  have hT : 0 ≤ kapaevTurningCauchyBound ρ := by
    unfold kapaevTurningCauchyBound
    positivity
  have hS : 0 ≤ kapaevSaddleCircleUniformBound := ENNReal.toReal_nonneg
  have hC : 0 ≤ kapaevCircleSaddleUniformBound := ENNReal.toReal_nonneg
  unfold kapaevMixedCauchyBound kapaevMixedCrossBound
  exact add_nonneg (add_nonneg hT (by norm_num))
    (add_nonneg hC (mul_nonneg (norm_nonneg _) (by positivity)))

private lemma exteriorHalfPhaseCrossBound_le {a : ℝ} (ha : 0 < a) :
    exteriorHalfPhaseCrossBound a ≤ uniformExteriorSaddleHalfBound := by
  calc
    _ = uniformExteriorSaddleHalfBound * Real.exp (-4 * a) := by
      dsimp only [uniformExteriorSaddleHalfBound, exteriorHalfPhaseCrossBound]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith only [ha]))

private lemma saddleHalfPhaseCrossBound_le {a : ℝ} (ha : 0 < a) :
    saddleHalfPhaseCrossBound a ≤ uniformSaddleExteriorHalfBound := by
  calc
    _ = uniformSaddleExteriorHalfBound * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by
      dsimp only [uniformSaddleExteriorHalfBound, saddleHalfPhaseCrossBound]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith only [saddleScale_pos ha]))

private lemma norm_cross_apply_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (L : E →L[ℂ] F) {C N : ℝ}
    (hC : ‖L‖ ≤ C) {f : E} (hN : ‖f‖ ≤ N) : ‖L f‖ ≤ C * N :=
  (ContinuousLinearMap.le_opNorm L f).trans
    (mul_le_mul hC hN (norm_nonneg _) ((norm_nonneg L).trans hC))

set_option maxHeartbeats 1000000 in
-- The six physical off-component estimates have different function spaces and measures.
private lemma norm_kapaevMixedCross_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevMixedDensity) (hg : ‖g‖ ≤ ‖f‖) :
    ‖kapaevMixedCross h f g‖ ≤ kapaevMixedCrossBound * ‖f‖ := by
  let k := ‖cauchyFactor⁻¹‖
  have hk : 0 ≤ k := norm_nonneg _
  let sc := kapaevSaddleCircleOperator h.positiveScale
    (mul_nonneg h.positiveScale.le h.positiveRadius.le) h.radius_le_scale
  let cs := kapaevCircleSaddleOperator h.positiveScale
    (mul_nonneg h.positiveScale.le h.positiveRadius.le) h.radius_le_scale
  let srPos := kapaevSaddleExteriorHalfOperator h.large (ε := 1) (by norm_num)
    h.positiveRadius
  let srNeg := kapaevSaddleExteriorHalfOperator h.large (ε := -1) (by norm_num)
    h.positiveRadius
  let rsPos := kapaevExteriorSaddleHalfOperator h.positiveScale (ε := 1) (by norm_num)
    h.positiveRadius h.physicalRadius
  let rsNeg := kapaevExteriorSaddleHalfOperator h.positiveScale (ε := -1) (by norm_num)
    h.positiveRadius h.physicalRadius
  have hSC : ‖sc g.2‖ ≤ kapaevSaddleCircleUniformBound * ‖f‖ :=
    norm_cross_apply_le sc (norm_kapaevSaddleCircleOperator_le _ _ _) ((norm_snd_le g).trans hg)
  have hCS : ‖cs g.1.1‖ ≤ kapaevCircleSaddleUniformBound * ‖f‖ :=
    norm_cross_apply_le cs (norm_kapaevCircleSaddleOperator_le _ _ _)
      ((norm_fst_le g.1).trans ((norm_fst_le g).trans hg))
  have hSrP : ‖srPos f.2‖ ≤ uniformSaddleExteriorHalfBound * ‖f‖ :=
    norm_cross_apply_le srPos ((norm_kapaevSaddleExteriorHalfOperator_le _ _ _).trans
      (saddleHalfPhaseCrossBound_le h.positiveScale)) (norm_snd_le f)
  have hSrN : ‖srNeg f.2‖ ≤ uniformSaddleExteriorHalfBound * ‖f‖ :=
    norm_cross_apply_le srNeg ((norm_kapaevSaddleExteriorHalfOperator_le _ _ _).trans
      (saddleHalfPhaseCrossBound_le h.positiveScale)) (norm_snd_le f)
  have he := (norm_snd_le f.1).trans (norm_fst_le f)
  have hRsP : ‖rsPos f.1.2.1‖ ≤ uniformExteriorSaddleHalfBound * ‖f‖ :=
    norm_cross_apply_le rsPos ((norm_kapaevExteriorSaddleHalfOperator_le _ _ _ _).trans
      (exteriorHalfPhaseCrossBound_le h.positiveScale)) ((norm_fst_le f.1.2).trans he)
  have hRsN : ‖rsNeg f.1.2.2‖ ≤ uniformExteriorSaddleHalfBound * ‖f‖ :=
    norm_cross_apply_le rsNeg ((norm_kapaevExteriorSaddleHalfOperator_le _ _ _ _).trans
      (exteriorHalfPhaseCrossBound_le h.positiveScale)) ((norm_snd_le f.1.2).trans he)
  have hc : 0 ≤ kapaevCircleSaddleUniformBound := ENNReal.toReal_nonneg
  have hs : 0 ≤ kapaevSaddleCircleUniformBound := ENNReal.toReal_nonneg
  have hr : 0 ≤ uniformSaddleExteriorHalfBound := by positivity
  have ht : 0 ≤ uniformExteriorSaddleHalfBound := by positivity
  have hB₁ : k * kapaevSaddleCircleUniformBound ≤ kapaevMixedCrossBound := by
    dsimp only [kapaevMixedCrossBound, k]
    nlinarith only [hc, mul_nonneg hk hr, mul_nonneg hk ht]
  have hB₂ : k * uniformSaddleExteriorHalfBound ≤ kapaevMixedCrossBound := by
    dsimp only [kapaevMixedCrossBound, k]
    nlinarith only [hc, mul_nonneg hk hs, mul_nonneg hk ht]
  have hB₃ : kapaevCircleSaddleUniformBound + k * (2 * uniformExteriorSaddleHalfBound) ≤
      kapaevMixedCrossBound := by
    dsimp only [kapaevMixedCrossBound, k]
    nlinarith only [mul_nonneg hk hs, mul_nonneg hk hr]
  change ‖((cauchyFactor⁻¹ • sc g.2, cauchyFactor⁻¹ • srPos f.2, cauchyFactor⁻¹ • srNeg f.2),
    cs g.1.1 + cauchyFactor⁻¹ • (rsPos f.1.2.1 + rsNeg f.1.2.2))‖ ≤ _
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · rw [norm_smul, ← show k = ‖cauchyFactor⁻¹‖ from rfl]
    exact (mul_le_mul_of_nonneg_left hSC hk).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _))
  · rw [norm_smul, ← show k = ‖cauchyFactor⁻¹‖ from rfl]
    exact (mul_le_mul_of_nonneg_left hSrP hk).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _))
  · rw [norm_smul, ← show k = ‖cauchyFactor⁻¹‖ from rfl]
    exact (mul_le_mul_of_nonneg_left hSrN hk).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _))
  · calc
      _ ≤ ‖cs g.1.1‖ + k * (‖rsPos f.1.2.1‖ + ‖rsNeg f.1.2.2‖) := by
        apply (norm_add_le _ _).trans
        rw [norm_smul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le _ _) hk)
      _ ≤ kapaevCircleSaddleUniformBound * ‖f‖ +
          k * (uniformExteriorSaddleHalfBound * ‖f‖ + uniformExteriorSaddleHalfBound * ‖f‖) :=
        add_le_add hCS (mul_le_mul_of_nonneg_left (add_le_add hRsP hRsN) hk)
      _ = (kapaevCircleSaddleUniformBound + k * (2 * uniformExteriorSaddleHalfBound)) * ‖f‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB₃ (norm_nonneg _)

/-- The complete lower operator is bounded uniformly in the original large parameter. -/
theorem norm_kapaevMixedCauchyBoundary_lower_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    ‖kapaevMixedCauchyBoundary h false f‖ ≤ kapaevMixedCauchyBound ρ * ‖f‖ := by
  let g := kapaevMixedPhysicalDensity h f
  have hg : ‖g‖ ≤ ‖f‖ := norm_kapaevMixedPhysicalDensity_le h f
  have hT : 0 ≤ kapaevTurningCauchyBound ρ := by
    unfold kapaevTurningCauchyBound
    have := h.positiveRadius
    positivity
  have hD : ‖(kapaevTurningCauchyBoundary h.positiveScale h.positiveRadius false g.1,
      lowerSaddleCauchyBoundary h.positiveScale g.2)‖ ≤
        (kapaevTurningCauchyBound ρ + (1 + 1600 / 3)) * ‖f‖ := by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · exact ((norm_kapaevTurningCauchyBoundary_lower_le h.positiveScale h.positiveRadius g.1).trans
        (mul_le_mul_of_nonneg_left ((norm_fst_le g).trans hg) hT)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
    · exact ((norm_lowerSaddleCauchyBoundary_le h.positiveScale g.2).trans
        (mul_le_mul_of_nonneg_left ((norm_snd_le g).trans hg) (by positivity))).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hT) (norm_nonneg _))
  change ‖(kapaevTurningCauchyBoundary h.positiveScale h.positiveRadius false g.1,
    lowerSaddleCauchyBoundary h.positiveScale g.2) + kapaevMixedCross h f g‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hD (norm_kapaevMixedCross_le h f g hg)).trans_eq
    (by unfold kapaevMixedCauchyBound; ring))

private lemma norm_kapaevSaddleHalfMul_gaussian_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : SaddleL2) :
    ‖kapaevSaddleHalfMul h f‖ ≤ Real.exp (-(24 / 5 : ℝ) * saddleScale a) * ‖f‖ := by
  unfold kapaevSaddleHalfMul
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulContourDensity_ae (q := 1) f (kapaevSaddleHalfPhaseDensity h.positiveScale)
    (by simpa using norm_kapaevSaddleHalfPhaseDensity_le_one h.positiveScale),
    kapaevSaddleHalfPhaseDensity_ae h.positiveScale] with s hs hPhase
  rw [hs, hPhase, norm_mul, mul_comm ‖f s‖]
  refine mul_le_mul_of_nonneg_right ((norm_kapaevSaddleHalfPhase_le h.positiveScale s).trans ?_)
    (norm_nonneg _)
  have hNeg : -(144 / 5 : ℝ) * saddleScale a * s ^ 2 ≤ 0 := by
    have hPos := mul_nonneg (saddleScale_pos h.positiveScale).le (sq_nonneg s)
    nlinarith only [hPos]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hNeg)

private lemma kapaevExteriorHalfMul_zero {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (hε : ε ^ 2 = 1) : kapaevExteriorHalfMul h hε 0 = 0 := by
  unfold kapaevExteriorHalfMul
  simpa only [sub_self] using mulContourDensity_sub (q := 1) (0 : CauchyHalfRayL2) 0
    (kapaevExteriorHalfPhaseDensity h.large hε h.positiveRadius h.physicalRadius)
    (by simpa using
      norm_kapaevExteriorHalfPhaseDensity_le_one h.large hε h.positiveRadius h.physicalRadius)

/-- A saddle-only density keeps the circle and both exterior densities zero. -/
theorem kapaevMixedPhysicalDensity_saddleOnly_turning_eq_zero {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : SaddleL2) :
    (kapaevMixedPhysicalDensity h ((0, 0, 0), f)).1 = 0 := by
  simp only [kapaevMixedPhysicalDensity, kapaevExteriorHalfMul_zero]
  rfl

/-- A saddle-only density gains the entire restored half phase in the
original mixed boundary norm, on the saddle and both exterior rays. -/
theorem norm_kapaevMixedCauchyBoundary_saddleOnly_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : SaddleL2) :
    ‖kapaevMixedCauchyBoundary h false ((0, 0, 0), f)‖ ≤
      (‖cauchyFactor⁻¹‖ * (kapaevSaddleCircleUniformBound + uniformSaddleExteriorHalfBound) +
        (1 + 1600 / 3)) * (Real.exp (-(24 / 5 : ℝ) * saddleScale a) * ‖f‖) := by
  let g := kapaevSaddleHalfMul h f
  let sc := kapaevSaddleCircleOperator h.positiveScale
    (mul_nonneg h.positiveScale.le h.positiveRadius.le) h.radius_le_scale
  let srP := kapaevSaddleExteriorHalfOperator h.large (ε := 1) (by norm_num)
    h.positiveRadius
  let srN := kapaevSaddleExteriorHalfOperator h.large (ε := -1) (by norm_num)
    h.positiveRadius
  have hPhysical : kapaevMixedPhysicalDensity h ((0, 0, 0), f) = ((0, 0, 0), g) := by
    simp only [kapaevMixedPhysicalDensity, kapaevExteriorHalfMul_zero, g]
  have hZero : kapaevTurningCauchyBoundary h.positiveScale h.positiveRadius false 0 = 0 := by
    simpa only [sub_self] using kapaevTurningCauchyBoundary_sub
      h.positiveScale h.positiveRadius (0 : KapaevTurningDensity) 0
  have hForm : kapaevMixedCauchyBoundary h false ((0, 0, 0), f) =
      ((cauchyFactor⁻¹ • sc g, cauchyFactor⁻¹ • srP f, cauchyFactor⁻¹ • srN f),
        lowerSaddleCauchyBoundary h.positiveScale g) := by
    unfold kapaevMixedCauchyBoundary
    rw [hPhysical]
    simp only [kapaevMixedCross, sc, srP, srN, Bool.false_eq_true, ite_false, map_zero,
      smul_zero, add_zero, Prod.mk_add_mk]
    rw [show (0, 0, 0) = (0 : KapaevTurningDensity) from rfl, hZero, zero_add]
  rw [hForm]
  let e := Real.exp (-(24 / 5 : ℝ) * saddleScale a) * ‖f‖
  let m := ‖cauchyFactor⁻¹‖
  let c := kapaevSaddleCircleUniformBound
  let d := uniformSaddleExteriorHalfBound
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hm : 0 ≤ m := norm_nonneg _
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := by dsimp only [d, uniformSaddleExteriorHalfBound]; positivity
  have hG : ‖g‖ ≤ e := norm_kapaevSaddleHalfMul_gaussian_le h f
  have hSC : ‖sc g‖ ≤ c * e :=
    norm_cross_apply_le sc (norm_kapaevSaddleCircleOperator_le _ _ _) hG
  have hs (L : SaddleL2 →L[ℂ] CauchyHalfRayL2)
      (hL : ‖L‖ ≤ saddleHalfPhaseCrossBound a) : ‖cauchyFactor⁻¹ • L f‖ ≤ (m * d) * e := by
    rw [norm_smul, ← show m = ‖cauchyFactor⁻¹‖ from rfl]
    have hf := norm_cross_apply_le L hL (le_refl ‖f‖)
    refine (mul_le_mul_of_nonneg_left hf hm).trans_eq ?_
    unfold saddleHalfPhaseCrossBound e d uniformSaddleExteriorHalfBound
    ring
  change ‖((cauchyFactor⁻¹ • sc g, cauchyFactor⁻¹ • srP f, cauchyFactor⁻¹ • srN f),
      lowerSaddleCauchyBoundary h.positiveScale g)‖ ≤ (m * (c + d) + (1 + 1600 / 3)) * e
  have hC : m * c ≤ m * (c + d) + (1 + 1600 / 3) := by
    nlinarith only [mul_nonneg hm hd]
  have hR : m * d ≤ m * (c + d) + (1 + 1600 / 3) := by
    nlinarith only [mul_nonneg hm hc]
  have hD : (1 + 1600 / 3 : ℝ) ≤ m * (c + d) + (1 + 1600 / 3) :=
    le_add_of_nonneg_left (mul_nonneg hm (add_nonneg hc hd))
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · rw [norm_smul]
    change m * ‖sc g‖ ≤ (m * (c + d) + (1 + 1600 / 3)) * e
    calc
      _ ≤ m * (c * e) := mul_le_mul_of_nonneg_left hSC hm
      _ = (m * c) * e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC he
  · exact (hs srP (norm_kapaevSaddleExteriorHalfOperator_le _ _ _)).trans
      (mul_le_mul_of_nonneg_right hR he)
  · exact (hs srN (norm_kapaevSaddleExteriorHalfOperator_le _ _ _)).trans
      (mul_le_mul_of_nonneg_right hR he)
  · exact ((norm_lowerSaddleCauchyBoundary_le h.positiveScale g).trans
      (mul_le_mul_of_nonneg_left hG (by norm_num))).trans (mul_le_mul_of_nonneg_right hD he)

end WP.Analysis.PainleveKapaevSaddleActual
