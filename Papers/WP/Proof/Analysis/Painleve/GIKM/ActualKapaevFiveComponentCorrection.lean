import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentResidual

/-! The small-norm problem for the original contour including the positive Airy segment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual
open scoped NNReal

/-- The componentwise essential bound on the original residual jump. -/
structure KapaevFiveComponentJumpBound {ρ : ℝ} (w : KapaevFiveComponentDensity ρ) (q : ℝ≥0) :
    Prop where
  four : KapaevMixedJumpBound w.1 q
  positive : ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ, ‖w.2 s‖ ≤ q

abbrev KapaevFiveComponentMatrixDensity (ρ : ℝ) := Fin 2 → Fin 2 → KapaevFiveComponentDensity ρ

private abbrev fourComponentPart {ρ : ℝ} (u : KapaevFiveComponentMatrixDensity ρ) :
    KapaevMixedMatrixDensity := fun i j => (u i j).1

private abbrev positiveTailPart {ρ : ℝ} (u : KapaevFiveComponentMatrixDensity ρ) :
    Fin 2 → Fin 2 → KapaevPositiveAiryTailL2 ρ := fun i j => (u i j).2

/-- Multiply by the phase-factored jump on its original five components. -/
def mulKapaevFiveComponentJump {ρ : ℝ} (u w : KapaevFiveComponentMatrixDensity ρ) {q : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) q) : KapaevFiveComponentMatrixDensity ρ :=
  let m := mulKapaevMixedMatrixJump (fourComponentPart u) (fourComponentPart w) (fun i j => (hw i j).four)
  let p := mulContourMatrixJump (positiveTailPart u) (positiveTailPart w) (fun i j => (hw i j).positive)
  fun i j => (m i j, p i j)

theorem mulKapaevFiveComponentJump_sub {ρ : ℝ} (u v w : KapaevFiveComponentMatrixDensity ρ) {q : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) q) :
    mulKapaevFiveComponentJump (u - v) w hw =
      mulKapaevFiveComponentJump u w hw - mulKapaevFiveComponentJump v w hw := by
  have hm : fourComponentPart (u - v) = fourComponentPart u - fourComponentPart v := rfl
  have hp : positiveTailPart (u - v) = positiveTailPart u - positiveTailPart v := rfl
  funext i j
  simp only [mulKapaevFiveComponentJump, hm, hp, mulKapaevMixedMatrixJump_sub,
    mulContourMatrixJump_sub, Pi.sub_apply, Prod.mk_sub_mk]

theorem norm_mulKapaevFiveComponentJump_le {ρ : ℝ} (u w : KapaevFiveComponentMatrixDensity ρ)
    {q : ℝ≥0} (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) q) :
    ‖mulKapaevFiveComponentJump u w hw‖ ≤ 2 * (q : ℝ) * ‖u‖ := by
  let m := mulKapaevMixedMatrixJump (fourComponentPart u) (fourComponentPart w) (fun i j => (hw i j).four)
  let p := mulContourMatrixJump (positiveTailPart u) (positiveTailPart w) (fun i j => (hw i j).positive)
  have hU := norm_nonneg u
  have hm : ‖fourComponentPart u‖ ≤ ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg hU).mpr fun i => (pi_norm_le_iff_of_nonneg hU).mpr fun j => ?_
    exact (norm_fst_le (u i j)).trans ((norm_le_pi_norm (u i) j).trans (norm_le_pi_norm u i))
  have hp : ‖positiveTailPart u‖ ≤ ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg hU).mpr fun i => (pi_norm_le_iff_of_nonneg hU).mpr fun j => ?_
    exact (norm_snd_le (u i j)).trans ((norm_le_pi_norm (u i) j).trans (norm_le_pi_norm u i))
  have hM : ‖m‖ ≤ 2 * (q : ℝ) * ‖u‖ := (norm_mulKapaevMixedMatrixJump_le _ _ _).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  have hP : ‖p‖ ≤ 2 * (q : ℝ) * ‖u‖ := (norm_mulContourMatrixJump_le _ _ _).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))
  have hB : 0 ≤ 2 * (q : ℝ) * ‖u‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i => (pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_
  exact norm_prod_le_iff.mpr ⟨((norm_le_pi_norm (m i) j).trans (norm_le_pi_norm m i)).trans hM,
    ((norm_le_pi_norm (p i) j).trans (norm_le_pi_norm p i)).trans hP⟩

/-- Apply the simultaneous physical contour traces to each matrix entry. -/
def kapaevFiveComponentMatrixBoundary {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (upper : Bool)
    (f : KapaevFiveComponentMatrixDensity ρ) : KapaevFiveComponentMatrixDensity ρ :=
  fun i j => kapaevFiveComponentBoundary h upper (f i j)

theorem kapaevFiveComponentMatrixBoundary_sub {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevFiveComponentMatrixDensity ρ) :
    kapaevFiveComponentMatrixBoundary h false (f - g) =
      kapaevFiveComponentMatrixBoundary h false f - kapaevFiveComponentMatrixBoundary h false g := by
  funext i j
  exact kapaevFiveComponentBoundary_sub h (f i j) (g i j)

theorem norm_kapaevFiveComponentMatrixBoundary_lower_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentMatrixDensity ρ) :
    ‖kapaevFiveComponentMatrixBoundary h false f‖ ≤ kapaevFiveComponentBound ρ * ‖f‖ := by
  have hM := kapaevFiveComponentBound_nonneg h.positiveRadius
  have hB := mul_nonneg hM (norm_nonneg f)
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i => (pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_
  exact (norm_kapaevFiveComponentBoundary_lower_le h (f i j)).trans
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) hM)

/-- The five-component problem with the bounded physical jump has a unique correction. -/
theorem existsUnique_kapaevFiveComponentMatrixCorrection {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (w : KapaevFiveComponentMatrixDensity ρ) {q : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) q)
    (hSmall : kapaevFiveComponentBound ρ * (2 * (q : ℝ)) < 1) :
    ∃! u : KapaevFiveComponentMatrixDensity ρ,
      u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw) ∧
        ‖u‖ ≤ kapaevFiveComponentBound ρ * ‖w‖ / (1 - kapaevFiveComponentBound ρ * (2 * (q : ℝ))) := by
  let M : ℝ≥0 := ⟨kapaevFiveComponentBound ρ, kapaevFiveComponentBound_nonneg h.positiveRadius⟩
  have hM : M * (2 * q) < 1 := by exact_mod_cast hSmall
  have hMC : (M : ℝ) = kapaevFiveComponentBound ρ := rfl
  have hB (u : KapaevFiveComponentMatrixDensity ρ) :
      ‖mulKapaevFiveComponentJump u w hw‖ ≤ (↑(2 * q) : ℝ) * ‖u‖ := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using norm_mulKapaevFiveComponentJump_le u w hw
  have H := existsUnique_contour_small_norm_correction
    (kapaevFiveComponentMatrixBoundary h false) (fun u => mulKapaevFiveComponentJump u w hw) w hM
    (kapaevFiveComponentMatrixBoundary_sub h) (fun u v => mulKapaevFiveComponentJump_sub u v w hw)
    (norm_kapaevFiveComponentMatrixBoundary_lower_le h) hB
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, hMC] using H

theorem kapaevFiveComponentMatrixCorrection_jump {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (u w : KapaevFiveComponentMatrixDensity ρ) {q : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) q)
    (hu : u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw)) :
    let p := w + mulKapaevFiveComponentJump u w hw
    ∀ i j, kapaevFiveComponentMatrixBoundary h true p i j =
      u i j + kapaevFiveComponentPhysicalDensity h (p i j) := by
  intro p i j
  have h := kapaevFiveComponentBoundary_jump h (p i j)
  change kapaevFiveComponentMatrixBoundary _ true p i j -
    kapaevFiveComponentMatrixBoundary _ false p i j = _ at h
  rw [← congrFun (congrFun hu i) j] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end WP.Analysis.PainleveKapaevSaddleActual
