import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevTurningCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourMatrixDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourSmallNorm

/-! The matrix correction on the original matching circle and both exterior rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Filter MeasureTheory Set PainleveCauchyActual
open scoped NNReal BigOperators

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- The three original jump components with their own measures. -/
structure KapaevTurningJumpBound (w : KapaevTurningDensity) (q : ℝ≥0) : Prop where
  circle : ∀ᵐ t ∂angularMeasure, ‖w.1 t‖ ≤ q
  positive : ∀ᵐ t ∂rayMeasure, ‖w.2.1 t‖ ≤ q
  negative : ∀ᵐ t ∂rayMeasure, ‖w.2.2 t‖ ≤ q

/-- A matrix density for the simultaneous physical turning contour. -/
abbrev KapaevTurningMatrixDensity := Fin 2 → Fin 2 → KapaevTurningDensity

private def turningMulDensity (u w : KapaevTurningDensity) {q : ℝ≥0}
    (hw : KapaevTurningJumpBound w q) : KapaevTurningDensity :=
  (mulContourDensity u.1 w.1 hw.circle,
    mulContourDensity u.2.1 w.2.1 hw.positive,
    mulContourDensity u.2.2 w.2.2 hw.negative)

private lemma norm_turningMulDensity_le (u w : KapaevTurningDensity) {q : ℝ≥0}
    (hw : KapaevTurningJumpBound w q) : ‖turningMulDensity u w hw‖ ≤ (q : ℝ) * ‖u‖ := by
  have hC := norm_fst_le u
  have hP := (norm_fst_le u.2).trans (norm_snd_le u)
  have hN := (norm_snd_le u.2).trans (norm_snd_le u)
  exact norm_prod_le_iff.mpr
    ⟨(norm_mulContourDensity_le _ _ hw.circle).trans (mul_le_mul_of_nonneg_left hC q.coe_nonneg),
      norm_prod_le_iff.mpr
        ⟨(norm_mulContourDensity_le _ _ hw.positive).trans
          (mul_le_mul_of_nonneg_left hP q.coe_nonneg),
          (norm_mulContourDensity_le _ _ hw.negative).trans
            (mul_le_mul_of_nonneg_left hN q.coe_nonneg)⟩⟩

private lemma turningMulDensity_sub (u v w : KapaevTurningDensity) {q : ℝ≥0}
    (hw : KapaevTurningJumpBound w q) :
    turningMulDensity (u - v) w hw = turningMulDensity u w hw - turningMulDensity v w hw := by
  exact Prod.ext (mulContourDensity_sub _ _ _ hw.circle)
    (Prod.ext (mulContourDensity_sub _ _ _ hw.positive) (mulContourDensity_sub _ _ _ hw.negative))

/-- Right matrix multiplication by the bounded jump, using each original contour measure. -/
def mulKapaevTurningMatrixJump (u w : KapaevTurningMatrixDensity) {q : ℝ≥0}
    (hw : ∀ i j, KapaevTurningJumpBound (w i j) q) : KapaevTurningMatrixDensity :=
  fun i j => ∑ k, turningMulDensity (u i k) (w k j) (hw k j)

theorem norm_mulKapaevTurningMatrixJump_le (u w : KapaevTurningMatrixDensity) {q : ℝ≥0}
    (hw : ∀ i j, KapaevTurningJumpBound (w i j) q) :
    ‖mulKapaevTurningMatrixJump u w hw‖ ≤ 2 * (q : ℝ) * ‖u‖ := by
  have h₀ : 0 ≤ 2 * (q : ℝ) * ‖u‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i =>
    (pi_norm_le_iff_of_nonneg h₀).mpr fun j => ?_
  calc
    _ ≤ ∑ k, ‖turningMulDensity (u i k) (w k j) (hw k j)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, (q : ℝ) * ‖u‖ := by
      apply Finset.sum_le_sum
      intro k _
      have hEntry := (norm_le_pi_norm (u i) k).trans (norm_le_pi_norm u i)
      exact (norm_turningMulDensity_le _ _ _).trans (mul_le_mul_of_nonneg_left hEntry q.coe_nonneg)
    _ = _ := by simp [mul_assoc]

theorem mulKapaevTurningMatrixJump_sub (u v w : KapaevTurningMatrixDensity) {q : ℝ≥0}
    (hw : ∀ i j, KapaevTurningJumpBound (w i j) q) :
    mulKapaevTurningMatrixJump (u - v) w hw =
      mulKapaevTurningMatrixJump u w hw - mulKapaevTurningMatrixJump v w hw := by
  funext i j
  simp only [mulKapaevTurningMatrixJump, Pi.sub_apply, turningMulDensity_sub,
    Finset.sum_sub_distrib]

theorem mulKapaevTurningMatrixJump_sub_right (u w v : KapaevTurningMatrixDensity)
    {qw qv qd : ℝ≥0} (hw : ∀ i j, KapaevTurningJumpBound (w i j) qw)
    (hv : ∀ i j, KapaevTurningJumpBound (v i j) qv)
    (hd : ∀ i j, KapaevTurningJumpBound ((w - v) i j) qd) :
    mulKapaevTurningMatrixJump u (w - v) hd =
      mulKapaevTurningMatrixJump u w hw - mulKapaevTurningMatrixJump u v hv := by
  funext i j
  simp only [mulKapaevTurningMatrixJump, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact Prod.ext (mulContourDensity_sub_right _ _ _ (hw k j).circle (hv k j).circle (hd k j).circle)
    (Prod.ext (mulContourDensity_sub_right _ _ _ (hw k j).positive (hv k j).positive
      (hd k j).positive) (mulContourDensity_sub_right _ _ _ (hw k j).negative (hv k j).negative
      (hd k j).negative))

theorem mulKapaevTurningMatrixJump_zero_right (u v : KapaevTurningMatrixDensity) {q : ℝ≥0}
    (h : ∀ i j, KapaevTurningJumpBound (v i j) q) (hv : v = 0) :
    mulKapaevTurningMatrixJump u v h = 0 := by
  subst v
  funext i j
  change (∑ k, turningMulDensity (u i k) 0 (h k j)) = 0
  apply Finset.sum_eq_zero
  intro k _
  exact Prod.ext (mulContourDensity_zero_right _ (h k j).circle)
    (Prod.ext (mulContourDensity_zero_right _ (h k j).positive)
      (mulContourDensity_zero_right _ (h k j).negative))

/-- Apply the original contour's Cauchy boundary values to each matrix entry. -/
def kapaevTurningMatrixBoundary {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (upper : Bool)
    (f : KapaevTurningMatrixDensity) : KapaevTurningMatrixDensity :=
  fun i j => kapaevTurningCauchyBoundary ha hρ upper (f i j)

private lemma kapaevTurningMatrixBoundary_sub {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f g : KapaevTurningMatrixDensity) :
    kapaevTurningMatrixBoundary ha hρ false (f - g) =
      kapaevTurningMatrixBoundary ha hρ false f - kapaevTurningMatrixBoundary ha hρ false g := by
  funext i j
  exact kapaevTurningCauchyBoundary_sub ha hρ (f i j) (g i j)

private lemma kapaevTurningCauchyBound_nonneg {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ kapaevTurningCauchyBound ρ := by
  unfold kapaevTurningCauchyBound
  positivity

private lemma norm_kapaevTurningMatrixBoundary_lower_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f : KapaevTurningMatrixDensity) :
    ‖kapaevTurningMatrixBoundary ha hρ false f‖ ≤ kapaevTurningCauchyBound ρ * ‖f‖ := by
  have hm := kapaevTurningCauchyBound_nonneg hρ
  have h : 0 ≤ kapaevTurningCauchyBound ρ * ‖f‖ := mul_nonneg hm (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg h).mpr fun i => (pi_norm_le_iff_of_nonneg h).mpr fun j => ?_
  exact (norm_kapaevTurningCauchyBoundary_lower_le ha hρ (f i j)).trans
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) hm)

/-- The normalized equation on the three actual turning components has a unique correction. -/
theorem existsUnique_kapaevTurningMatrixCorrection {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (w : KapaevTurningMatrixDensity) {q : ℝ≥0} (hw : ∀ i j, KapaevTurningJumpBound (w i j) q)
    (hSmall : kapaevTurningCauchyBound ρ * (2 * (q : ℝ)) < 1) :
    ∃! u : KapaevTurningMatrixDensity,
      u = kapaevTurningMatrixBoundary ha hρ false (w + mulKapaevTurningMatrixJump u w hw) ∧
        ‖u‖ ≤ kapaevTurningCauchyBound ρ * ‖w‖ /
          (1 - kapaevTurningCauchyBound ρ * (2 * (q : ℝ))) := by
  let M : ℝ≥0 := ⟨kapaevTurningCauchyBound ρ, kapaevTurningCauchyBound_nonneg hρ⟩
  have hM : M * (2 * q) < 1 := by exact_mod_cast hSmall
  have hMC : (M : ℝ) = kapaevTurningCauchyBound ρ := rfl
  have hBound (u : KapaevTurningMatrixDensity) :
      ‖mulKapaevTurningMatrixJump u w hw‖ ≤ (↑(2 * q) : ℝ) * ‖u‖ := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using norm_mulKapaevTurningMatrixJump_le u w hw
  have h := existsUnique_contour_small_norm_correction
    (kapaevTurningMatrixBoundary ha hρ false) (fun u => mulKapaevTurningMatrixJump u w hw)
    w hM (kapaevTurningMatrixBoundary_sub ha hρ)
    (fun u v => mulKapaevTurningMatrixJump_sub u v w hw)
    (norm_kapaevTurningMatrixBoundary_lower_le ha hρ) hBound
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, hMC] using h

/-- The affine matrix traces of this correction have the physical multiplicative jump. -/
theorem kapaevTurningMatrixCorrection_jump {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (u w : KapaevTurningMatrixDensity) {q : ℝ≥0} (hw : ∀ i j, KapaevTurningJumpBound (w i j) q)
    (hu : u = kapaevTurningMatrixBoundary ha hρ false (w + mulKapaevTurningMatrixJump u w hw)) :
    kapaevTurningMatrixBoundary ha hρ true (w + mulKapaevTurningMatrixJump u w hw) =
      u + w + mulKapaevTurningMatrixJump u w hw := by
  let p := w + mulKapaevTurningMatrixJump u w hw
  have hJump : kapaevTurningMatrixBoundary ha hρ true p -
      kapaevTurningMatrixBoundary ha hρ false p = p := by
    funext i j
    exact kapaevTurningCauchyBoundary_jump ha hρ (p i j)
  calc
    _ = p + kapaevTurningMatrixBoundary ha hρ false p := sub_eq_iff_eq_add.mp hJump
    _ = _ := by rw [← hu]; dsimp [p]; abel

end WP.Analysis.PainleveKapaevSaddleActual
