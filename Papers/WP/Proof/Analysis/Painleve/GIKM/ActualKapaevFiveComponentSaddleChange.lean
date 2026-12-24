import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentQuadraticBound
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleNorm

/-! Changing the Stokes multiplier changes only the physical saddle residual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set Matrix PainleveCauchyActual
open scoped NNReal Matrix.Norms.Elementwise

theorem kapaevSplitSaddleResidualDensity_sub {a : ℝ} (ha : 1 ≤ a) (σ τ : ℂ) (i j : Fin 2) :
    kapaevSplitSaddleResidualDensity ha σ i j - kapaevSplitSaddleResidualDensity ha τ i j =
      kapaevVariableSaddleResidualDensity ha (σ - τ) i j := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (kapaevSplitSaddleResidualDensity ha σ i j)
    (kapaevSplitSaddleResidualDensity ha τ i j), kapaevSplitSaddleResidualDensity_ae ha σ i j,
    kapaevSplitSaddleResidualDensity_ae ha τ i j,
    kapaevVariableSaddleResidualDensity_ae ha (σ - τ) i j] with q hq hσ hτ hD
  rw [hq, Pi.sub_apply, hσ, hτ, hD]
  by_cases hy : q < 0 <;>
    simp only [hy, if_true, if_false, kapaevVariableSaddleResidualEntry] <;> ring

/-- The overlapping positive jump cancels when the saddle multiplier changes. -/
theorem kapaevFiveComponentResidualDensity_sub {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ τ : ℂ) (i j : Fin 2) :
    kapaevFiveComponentResidualDensity h σ i j - kapaevFiveComponentResidualDensity h τ i j =
      (((0, 0, 0), kapaevVariableSaddleResidualDensity h.large (σ - τ) i j), 0) := by
  have hT : (kapaevStraightMixedResidualDensity h σ i j).1 =
      (kapaevStraightMixedResidualDensity h τ i j).1 := rfl
  simp only [kapaevFiveComponentResidualDensity, hT, Prod.mk_sub_mk, sub_self,
    kapaevSplitSaddleResidualDensity_sub]
  rfl

theorem exists_norm_kapaevFiveComponentResidualDifference_gaussian_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (σ τ : ℂ),
      ‖kapaevFiveComponentResidualDensity h σ - kapaevFiveComponentResidualDensity h τ‖ ≤
        K * ‖σ - τ‖ * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by
  obtain ⟨K, hK, hHead⟩ := exists_norm_kapaevVariableSaddleResidualDensity_gaussian_le
  refine ⟨K, hK, ?_⟩
  intro a ρ h σ τ
  have hB : 0 ≤ K * ‖σ - τ‖ * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by positivity
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i => (pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_
  simp only [Pi.sub_apply, kapaevFiveComponentResidualDensity_sub]
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, hHead h.large (σ - τ) i j⟩, ?_⟩
  · change ‖(0 : KapaevTurningDensity)‖ ≤ _
    simpa only [norm_zero] using hB
  · simpa only [norm_zero] using hB

/-- The essential bound on the original saddle residual with a changed multiplier. -/
def kapaevSaddleMultiplierResidualBound (a : ℝ) (σ : ℂ) : ℝ≥0 :=
  ⟨3 * Real.sqrt (3 * a) * ‖σ‖ * Real.exp (-(24 / 5 : ℝ) * saddleScale a), by positivity⟩

theorem norm_kapaevVariableSaddleResidualDensity_halfPhase_le {a : ℝ}
    (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      ‖kapaevVariableSaddleResidualDensity ha σ i j s‖ ≤ kapaevSaddleMultiplierResidualBound a σ := by
  filter_upwards [kapaevVariableSaddleResidualDensity_ae ha σ i j] with q hq
  have hM := (Matrix.norm_entry_le_entrywise_sup_norm (kapaevVariableSaddleMatrix a q)
    (i := i) (j := j)).trans (norm_kapaevVariableSaddleMatrix_sqrt_le ha q)
  have hE := norm_kapaevSaddleHalfPhase_one_add_abs_le ha q
  rw [hq, kapaevVariableSaddleResidualEntry, norm_mul, norm_mul, norm_div, Complex.norm_two]
  calc
    _ ≤ ‖σ‖ / 2 * (3 * Real.sqrt (3 * a) * (1 + |q|)) * ‖kapaevSaddleHalfPhase a q‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (norm_nonneg _)
    _ = (‖σ‖ / 2 * (3 * Real.sqrt (3 * a))) * ((1 + |q|) * ‖kapaevSaddleHalfPhase a q‖) := by ring
    _ ≤ (‖σ‖ / 2 * (3 * Real.sqrt (3 * a))) * (2 * Real.exp (-(24 / 5 : ℝ) * saddleScale a)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by
      change _ = 3 * Real.sqrt (3 * a) * ‖σ‖ * Real.exp (-(24 / 5 : ℝ) * saddleScale a)
      ring

theorem kapaevFiveComponentResidualDifference_jumpBound {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ τ : ℂ) (i j : Fin 2) :
    KapaevFiveComponentJumpBound
      ((kapaevFiveComponentResidualDensity h σ - kapaevFiveComponentResidualDensity h τ) i j)
      (kapaevSaddleMultiplierResidualBound a (σ - τ)) := by
  simp only [Pi.sub_apply, kapaevFiveComponentResidualDensity_sub]
  refine ⟨⟨⟨?_, ?_, ?_⟩, norm_kapaevVariableSaddleResidualDensity_halfPhase_le h.large _ i j⟩, ?_⟩
  all_goals
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := (2 : ENNReal)) (μ := _)] with x hx
    rw [hx, Pi.zero_apply, norm_zero]
    exact (kapaevSaddleMultiplierResidualBound a (σ - τ)).coe_nonneg

theorem mulKapaevFiveComponentJump_sub_right {ρ : ℝ} (u w v : KapaevFiveComponentMatrixDensity ρ)
    {qw qv qd : ℝ≥0} (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) qw)
    (hv : ∀ i j, KapaevFiveComponentJumpBound (v i j) qv)
    (hd : ∀ i j, KapaevFiveComponentJumpBound ((w - v) i j) qd) :
    mulKapaevFiveComponentJump u (w - v) hd =
      mulKapaevFiveComponentJump u w hw - mulKapaevFiveComponentJump u v hv := by
  let W (z : KapaevFiveComponentMatrixDensity ρ) : KapaevMixedMatrixDensity := fun i j => (z i j).1
  let P (z : KapaevFiveComponentMatrixDensity ρ) :
      Fin 2 → Fin 2 → KapaevPositiveAiryTailL2 ρ := fun i j => (z i j).2
  have hW := mulKapaevMixedMatrixJump_sub_right (W u) (W w) (W v)
    (fun i j => (hw i j).four) (fun i j => (hv i j).four) (fun i j => (hd i j).four)
  have hP := mulContourMatrixJump_sub_right (P u) (P w) (P v)
    (fun i j => (hw i j).positive) (fun i j => (hv i j).positive) (fun i j => (hd i j).positive)
  funext i j
  exact Prod.ext (congrFun (congrFun hW i) j) (congrFun (congrFun hP i) j)

theorem mulKapaevFiveComponentJump_saddleOnly {ρ : ℝ}
    (u w : KapaevFiveComponentMatrixDensity ρ) {q : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) q)
    (hW : ∀ i j, (w i j).1.1 = 0 ∧ (w i j).2 = 0) :
    ∀ i j, (mulKapaevFiveComponentJump u w hw i j).1.1 = 0 ∧
      (mulKapaevFiveComponentJump u w hw i j).2 = 0 := by
  let W (z : KapaevFiveComponentMatrixDensity ρ) : KapaevMixedMatrixDensity := fun i j => (z i j).1
  let P (z : KapaevFiveComponentMatrixDensity ρ) :
      Fin 2 → Fin 2 → KapaevPositiveAiryTailL2 ρ := fun i j => (z i j).2
  have hM := mulKapaevMixedMatrixJump_turning_eq_zero (W u) (W w)
    (fun i j => (hw i j).four) (fun i j => (hW i j).1)
  have hP : P w = 0 := funext fun i => funext fun j => (hW i j).2
  have hZero (z : ContourMatrixDensity (kapaevPositiveAiryTailMeasure ρ)) (hz : z = 0)
      (hB : ∀ i j, ∀ᵐ x ∂kapaevPositiveAiryTailMeasure ρ, ‖z i j x‖ ≤ q) :
      mulContourMatrixJump (P u) z hB = 0 := by
    subst z
    funext i j
    simp only [mulContourMatrixJump, mulContourDensity_zero_right, Finset.sum_const_zero, Pi.zero_apply]
  have hZ := hZero (P w) hP (fun i j => (hw i j).positive)
  exact fun i j => ⟨hM i j, congrFun (congrFun hZ i) j⟩

private lemma norm_kapaevFiveComponentMatrixBoundary_saddleOnly_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentMatrixDensity ρ)
    (hf : ∀ i j, (f i j).1.1 = 0 ∧ (f i j).2 = 0) :
    ‖kapaevFiveComponentMatrixBoundary h false f‖ ≤
      kapaevFiveComponentSaddleOnlyBound * (Real.exp (-(24 / 5 : ℝ) * saddleScale a) * ‖f‖) := by
  let C := kapaevFiveComponentSaddleOnlyBound
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  have hC : 0 ≤ C := kapaevFiveComponentSaddleOnlyBound_nonneg
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hBound := mul_nonneg hC (mul_nonneg hE (norm_nonneg f))
  refine (pi_norm_le_iff_of_nonneg hBound).mpr fun i => (pi_norm_le_iff_of_nonneg hBound).mpr fun j => ?_
  have hForm : f i j = (((0, 0, 0), (f i j).1.2), 0) :=
    Prod.ext (Prod.ext (hf i j).1 rfl) (hf i j).2
  have hMon : ‖(f i j).1.2‖ ≤ ‖f‖ :=
    (norm_snd_le (f i j).1).trans ((norm_fst_le (f i j)).trans
      ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)))
  change ‖kapaevFiveComponentBoundary h false (f i j)‖ ≤ _
  rw [hForm]
  exact (norm_kapaevFiveComponentBoundary_saddleOnly_le h _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMon hE) hC)

private lemma kapaevFiveComponentMatrixBoundary_add {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevFiveComponentMatrixDensity ρ) :
    kapaevFiveComponentMatrixBoundary h false (f + g) =
      kapaevFiveComponentMatrixBoundary h false f + kapaevFiveComponentMatrixBoundary h false g := by
  apply sub_eq_iff_eq_add.mp
  rw [← kapaevFiveComponentMatrixBoundary_sub, add_sub_cancel_right]

/-- A saddle-only change retains the restored half phase in the full five-component correction. -/
theorem norm_kapaevFiveComponentCorrection_difference_saddleOnly_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (u v w z : KapaevFiveComponentMatrixDensity ρ)
    {qw qz qd : ℝ≥0} (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) qw)
    (hz : ∀ i j, KapaevFiveComponentJumpBound (z i j) qz)
    (hd : ∀ i j, KapaevFiveComponentJumpBound ((w - z) i j) qd)
    (hSaddle : ∀ i j, ((w - z) i j).1.1 = 0 ∧ ((w - z) i j).2 = 0)
    (hSmall : kapaevFiveComponentBound ρ * (2 * (qw : ℝ)) < 1)
    (hu : u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw))
    (hv : v = kapaevFiveComponentMatrixBoundary h false (z + mulKapaevFiveComponentJump v z hz)) :
    ‖u - v‖ ≤
      kapaevFiveComponentSaddleOnlyBound * (Real.exp (-(24 / 5 : ℝ) * saddleScale a) *
        (‖w - z‖ + 2 * (qd : ℝ) * ‖v‖)) /
        (1 - kapaevFiveComponentBound ρ * (2 * (qw : ℝ))) := by
  let d := w - z
  let b := mulKapaevFiveComponentJump (u - v) w hw
  let s := d + mulKapaevFiveComponentJump v d hd
  let C := kapaevFiveComponentSaddleOnlyBound
  let M := kapaevFiveComponentBound ρ
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  let R := C * (E * (‖d‖ + 2 * (qd : ℝ) * ‖v‖))
  have hY : u - v = kapaevFiveComponentMatrixBoundary h false (b + s) := by
    conv_lhs => rw [hu, hv, ← kapaevFiveComponentMatrixBoundary_sub]
    congr 1
    unfold b s d
    rw [mulKapaevFiveComponentJump_sub, mulKapaevFiveComponentJump_sub_right v w z hw hz hd]
    abel
  have hsupp := mulKapaevFiveComponentJump_saddleOnly v d hd hSaddle
  have hS (i j : Fin 2) : (s i j).1.1 = 0 ∧ (s i j).2 = 0 := by
    constructor
    · change (d i j).1.1 + (mulKapaevFiveComponentJump v d hd i j).1.1 = 0
      rw [(hSaddle i j).1, (hsupp i j).1, zero_add]
    · change (d i j).2 + (mulKapaevFiveComponentJump v d hd i j).2 = 0
      rw [(hSaddle i j).2, (hsupp i j).2, zero_add]
  have hs : ‖kapaevFiveComponentMatrixBoundary h false s‖ ≤ R := by
    have hn : ‖s‖ ≤ ‖d‖ + 2 * (qd : ℝ) * ‖v‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_mulKapaevFiveComponentJump_le v d hd))
    exact (norm_kapaevFiveComponentMatrixBoundary_saddleOnly_le h s hS).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
        kapaevFiveComponentSaddleOnlyBound_nonneg)
  have hb : ‖kapaevFiveComponentMatrixBoundary h false b‖ ≤ M * (2 * (qw : ℝ) * ‖u - v‖) :=
    (norm_kapaevFiveComponentMatrixBoundary_lower_le h b).trans
      (mul_le_mul_of_nonneg_left (norm_mulKapaevFiveComponentJump_le (u - v) w hw)
        (kapaevFiveComponentBound_nonneg h.positiveRadius))
  have hL : ‖u - v‖ ≤ M * (2 * (qw : ℝ) * ‖u - v‖) + R := by
    conv_lhs => rw [hY, kapaevFiveComponentMatrixBoundary_add]
    exact (norm_add_le _ _).trans (add_le_add hb hs)
  change ‖u - v‖ ≤ R / (1 - M * (2 * (qw : ℝ)))
  exact (le_div_iff₀ (sub_pos.mpr hSmall)).mpr (by linarith only [hL])

end WP.Analysis.PainleveKapaevSaddleActual
