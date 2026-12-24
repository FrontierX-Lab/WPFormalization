import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevTurningMatrixCorrection
import Papers.WP.Proof.Analysis.Painleve.GIKM.SaddleContourMatrixSmallNorm

/-! The matrix correction on the four components of the original mixed contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Filter MeasureTheory Set PainleveCauchyActual
open scoped NNReal

/-- The phase-factored jump is bounded on each original physical component. -/
structure KapaevMixedJumpBound (w : KapaevMixedDensity) (q : ℝ≥0) : Prop where
  turning : KapaevTurningJumpBound w.1 q
  saddle : ∀ᵐ t ∂(volume : Measure ℝ), ‖w.2 t‖ ≤ q

/-- Matrix densities on the original turning contour and the full original saddle. -/
abbrev KapaevMixedMatrixDensity := Fin 2 → Fin 2 → KapaevMixedDensity

private def mixedTurningPart (u : KapaevMixedMatrixDensity) : KapaevTurningMatrixDensity :=
  fun i j => (u i j).1

private def mixedSaddlePart (u : KapaevMixedMatrixDensity) : SaddleMatrixDensity :=
  fun i j => (u i j).2

private lemma norm_mixedTurningPart_le (u : KapaevMixedMatrixDensity) :
    ‖mixedTurningPart u‖ ≤ ‖u‖ := by
  have h := norm_nonneg u
  refine (pi_norm_le_iff_of_nonneg h).mpr fun i => (pi_norm_le_iff_of_nonneg h).mpr fun j => ?_
  exact (norm_fst_le (u i j)).trans ((norm_le_pi_norm (u i) j).trans (norm_le_pi_norm u i))

private lemma norm_mixedSaddlePart_le (u : KapaevMixedMatrixDensity) :
    ‖mixedSaddlePart u‖ ≤ ‖u‖ := by
  have h := norm_nonneg u
  refine (pi_norm_le_iff_of_nonneg h).mpr fun i => (pi_norm_le_iff_of_nonneg h).mpr fun j => ?_
  exact (norm_snd_le (u i j)).trans ((norm_le_pi_norm (u i) j).trans (norm_le_pi_norm u i))

/-- Right multiplication by the bounded residual matrix jump. -/
def mulKapaevMixedMatrixJump (u w : KapaevMixedMatrixDensity) {q : ℝ≥0}
    (hw : ∀ i j, KapaevMixedJumpBound (w i j) q) : KapaevMixedMatrixDensity :=
  let t := mulKapaevTurningMatrixJump (mixedTurningPart u) (mixedTurningPart w)
    (fun i j => (hw i j).turning)
  let s := mulContourMatrixJump (mixedSaddlePart u) (mixedSaddlePart w) (fun i j => (hw i j).saddle)
  fun i j => (t i j, s i j)

lemma mulKapaevMixedMatrixJump_sub (u v w : KapaevMixedMatrixDensity) {q : ℝ≥0}
    (hw : ∀ i j, KapaevMixedJumpBound (w i j) q) :
    mulKapaevMixedMatrixJump (u - v) w hw =
      mulKapaevMixedMatrixJump u w hw - mulKapaevMixedMatrixJump v w hw := by
  have ht : mixedTurningPart (u - v) = mixedTurningPart u - mixedTurningPart v := rfl
  have hs : mixedSaddlePart (u - v) = mixedSaddlePart u - mixedSaddlePart v := rfl
  funext i j
  simp only [mulKapaevMixedMatrixJump, ht, hs, mulKapaevTurningMatrixJump_sub,
    mulContourMatrixJump_sub, Pi.sub_apply, Prod.mk_sub_mk]

theorem mulKapaevMixedMatrixJump_sub_right (u w v : KapaevMixedMatrixDensity) {qw qv qd : ℝ≥0}
    (hw : ∀ i j, KapaevMixedJumpBound (w i j) qw) (hv : ∀ i j, KapaevMixedJumpBound (v i j) qv)
    (hd : ∀ i j, KapaevMixedJumpBound ((w - v) i j) qd) :
    mulKapaevMixedMatrixJump u (w - v) hd =
      mulKapaevMixedMatrixJump u w hw - mulKapaevMixedMatrixJump u v hv := by
  have ht := mulKapaevTurningMatrixJump_sub_right (mixedTurningPart u) (mixedTurningPart w)
    (mixedTurningPart v) (fun i j => (hw i j).turning) (fun i j => (hv i j).turning)
    (fun i j => (hd i j).turning)
  have hs := mulContourMatrixJump_sub_right (mixedSaddlePart u) (mixedSaddlePart w)
    (mixedSaddlePart v) (fun i j => (hw i j).saddle) (fun i j => (hv i j).saddle)
    (fun i j => (hd i j).saddle)
  funext i j
  exact Prod.ext (congrFun (congrFun ht i) j) (congrFun (congrFun hs i) j)

lemma mulKapaevMixedMatrixJump_turning_eq_zero (u v : KapaevMixedMatrixDensity)
    {q : ℝ≥0} (hv : ∀ i j, KapaevMixedJumpBound (v i j) q)
    (hV : ∀ i j, (v i j).1 = 0) :
    ∀ i j, (mulKapaevMixedMatrixJump u v hv i j).1 = 0 := by
  have h : mixedTurningPart v = 0 := funext fun i => funext fun j => hV i j
  have hT : mulKapaevTurningMatrixJump (mixedTurningPart u) (mixedTurningPart v)
      (fun i j => (hv i j).turning) = 0 :=
    mulKapaevTurningMatrixJump_zero_right _ _ _ h
  intro i j
  exact congrFun (congrFun hT i) j

lemma norm_mulKapaevMixedMatrixJump_le (u w : KapaevMixedMatrixDensity) {q : ℝ≥0}
    (hw : ∀ i j, KapaevMixedJumpBound (w i j) q) :
    ‖mulKapaevMixedMatrixJump u w hw‖ ≤ 2 * (q : ℝ) * ‖u‖ := by
  let t := mulKapaevTurningMatrixJump (mixedTurningPart u) (mixedTurningPart w)
    (fun i j => (hw i j).turning)
  let s := mulContourMatrixJump (mixedSaddlePart u) (mixedSaddlePart w) (fun i j => (hw i j).saddle)
  have h := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) q.coe_nonneg) (norm_nonneg u)
  have ht : ‖t‖ ≤ 2 * (q : ℝ) * ‖u‖ :=
    (norm_mulKapaevTurningMatrixJump_le _ _ _).trans
      (mul_le_mul_of_nonneg_left (norm_mixedTurningPart_le u) (by positivity))
  have hs : ‖s‖ ≤ 2 * (q : ℝ) * ‖u‖ :=
    (norm_mulContourMatrixJump_le _ _ _).trans
      (mul_le_mul_of_nonneg_left (norm_mixedSaddlePart_le u) (by positivity))
  refine (pi_norm_le_iff_of_nonneg h).mpr fun i => (pi_norm_le_iff_of_nonneg h).mpr fun j => ?_
  exact norm_prod_le_iff.mpr
    ⟨((norm_le_pi_norm (t i) j).trans (norm_le_pi_norm t i)).trans ht,
      ((norm_le_pi_norm (s i) j).trans (norm_le_pi_norm s i)).trans hs⟩

/-- The literal mixed-contour boundary operation on each matrix entry. -/
def kapaevMixedMatrixBoundary {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (upper : Bool)
    (f : KapaevMixedMatrixDensity) : KapaevMixedMatrixDensity :=
  fun i j => kapaevMixedCauchyBoundary h upper (f i j)

/-- Restore the physical phase in each of the original matrix densities. -/
def kapaevMixedMatrixPhysicalDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedMatrixDensity) : KapaevMixedMatrixDensity :=
  fun i j => kapaevMixedPhysicalDensity h (f i j)

private lemma kapaevMixedMatrixBoundary_sub {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevMixedMatrixDensity) :
    kapaevMixedMatrixBoundary h false (f - g) = kapaevMixedMatrixBoundary h false f -
      kapaevMixedMatrixBoundary h false g := by
  funext i j
  exact kapaevMixedCauchyBoundary_sub h (f i j) (g i j)

private lemma kapaevMixedMatrixBoundary_add {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevMixedMatrixDensity) :
    kapaevMixedMatrixBoundary h false (f + g) = kapaevMixedMatrixBoundary h false f +
      kapaevMixedMatrixBoundary h false g := by
  apply sub_eq_iff_eq_add.mp
  rw [← kapaevMixedMatrixBoundary_sub, add_sub_cancel_right]

private lemma norm_kapaevMixedMatrixBoundary_lower_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedMatrixDensity) :
    ‖kapaevMixedMatrixBoundary h false f‖ ≤ kapaevMixedCauchyBound ρ * ‖f‖ := by
  have hM := kapaevMixedCauchyBound_nonneg h.positiveRadius
  have hF : 0 ≤ kapaevMixedCauchyBound ρ * ‖f‖ := mul_nonneg hM (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hF).mpr fun i => (pi_norm_le_iff_of_nonneg hF).mpr fun j => ?_
  exact (norm_kapaevMixedCauchyBoundary_lower_le h (f i j)).trans
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)) hM)

private lemma norm_kapaevMixedMatrixBoundary_saddleOnly_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity)
    (hf : ∀ i j, (f i j).1 = 0) :
    ‖kapaevMixedMatrixBoundary h false f‖ ≤
      kapaevMixedSaddleOnlyBound * (Real.exp (-(24 / 5 : ℝ) * saddleScale a) * ‖f‖) := by
  have hN : 0 ≤ kapaevMixedSaddleOnlyBound * (Real.exp (-(24 / 5 : ℝ) * saddleScale a) * ‖f‖) :=
    mul_nonneg kapaevMixedSaddleOnlyBound_nonneg (by positivity)
  refine (pi_norm_le_iff_of_nonneg hN).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hN).mpr fun j => ?_
  have hF : f i j = ((0, 0, 0), (f i j).2) := Prod.ext (hf i j) rfl
  change ‖kapaevMixedCauchyBoundary h false (f i j)‖ ≤ _
  rw [hF]
  exact (norm_kapaevMixedCauchyBoundary_saddleOnly_le h (f i j).2).trans <|
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((norm_snd_le (f i j)).trans ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)))
      (Real.exp_nonneg _)) kapaevMixedSaddleOnlyBound_nonneg

/-- Altering only the saddle jump preserves a full half-phase gain in the correction difference. -/
theorem norm_kapaevMixedMatrixCorrection_saddle_change_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (w z u v : KapaevMixedMatrixDensity) {qw qz qd : ℝ≥0}
    (hw : ∀ i j, KapaevMixedJumpBound (w i j) qw) (hz : ∀ i j, KapaevMixedJumpBound (z i j) qz)
    (hd : ∀ i j, KapaevMixedJumpBound ((w - z) i j) qd)
    (ht : ∀ i j, (w i j).1 = (z i j).1)
    (hu : u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw))
    (hv : v = kapaevMixedMatrixBoundary h false (z + mulKapaevMixedMatrixJump v z hz))
    (hSmall : kapaevMixedCauchyBound ρ * (2 * (qw : ℝ)) < 1) :
    ‖u - v‖ ≤
      kapaevMixedSaddleOnlyBound * (Real.exp (-(24 / 5 : ℝ) * saddleScale a) *
        (‖w - z‖ + 2 * (qd : ℝ) * ‖v‖)) / (1 - kapaevMixedCauchyBound ρ * (2 * (qw : ℝ))) := by
  let d := w - z
  let y := u - v
  let s := d + mulKapaevMixedMatrixJump v d hd
  let b := mulKapaevMixedMatrixJump y w hw
  let M := kapaevMixedCauchyBound ρ
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  let R := kapaevMixedSaddleOnlyBound * (E * (‖d‖ + 2 * (qd : ℝ) * ‖v‖))
  have hY : y = kapaevMixedMatrixBoundary h false (b + s) := by
    change u - v = _
    calc
      u - v = kapaevMixedMatrixBoundary h false
          ((w + mulKapaevMixedMatrixJump u w hw) - (z + mulKapaevMixedMatrixJump v z hz)) := by
        rw [kapaevMixedMatrixBoundary_sub, ← hu, ← hv]
      _ = _ := by
        dsimp only [b, s, y, d]
        rw [mulKapaevMixedMatrixJump_sub, mulKapaevMixedMatrixJump_sub_right _ _ _ hw hz hd]
        congr 1
        abel
  have hD : ∀ i j, (d i j).1 = 0 := by
    intro i j
    change (w i j).1 - (z i j).1 = 0
    rw [ht, sub_self]
  have hS : ∀ i j, (s i j).1 = 0 := by
    intro i j
    change (d i j).1 + (mulKapaevMixedMatrixJump v d hd i j).1 = 0
    rw [hD, mulKapaevMixedMatrixJump_turning_eq_zero v d hd hD, add_zero]
  have hs : ‖kapaevMixedMatrixBoundary h false s‖ ≤ R := by
    have hSNorm := (norm_add_le d (mulKapaevMixedMatrixJump v d hd)).trans
      (add_le_add_right (norm_mulKapaevMixedMatrixJump_le v d hd) ‖d‖)
    exact (norm_kapaevMixedMatrixBoundary_saddleOnly_le h s hS).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSNorm (by positivity))
        kapaevMixedSaddleOnlyBound_nonneg)
  have hb : ‖kapaevMixedMatrixBoundary h false b‖ ≤ M * (2 * (qw : ℝ) * ‖y‖) :=
    (norm_kapaevMixedMatrixBoundary_lower_le h b).trans
      (mul_le_mul_of_nonneg_left (norm_mulKapaevMixedMatrixJump_le y w hw)
        (kapaevMixedCauchyBound_nonneg h.positiveRadius))
  have hL : ‖y‖ ≤ M * (2 * (qw : ℝ) * ‖y‖) + R := by
    conv_lhs => rw [hY, kapaevMixedMatrixBoundary_add]
    exact (norm_add_le _ _).trans (add_le_add hb hs)
  change ‖y‖ ≤ R / (1 - M * (2 * (qw : ℝ)))
  apply (le_div_iff₀ (sub_pos.mpr hSmall)).mpr
  linarith only [hL]

/-- The complete mixed-contour matrix equation has the unique bounded correction. -/
theorem existsUnique_kapaevMixedMatrixCorrection {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (w : KapaevMixedMatrixDensity) {q : ℝ≥0} (hw : ∀ i j, KapaevMixedJumpBound (w i j) q)
    (hSmall : kapaevMixedCauchyBound ρ * (2 * (q : ℝ)) < 1) :
    ∃! u : KapaevMixedMatrixDensity,
      u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw) ∧
        ‖u‖ ≤ kapaevMixedCauchyBound ρ * ‖w‖ / (1 - kapaevMixedCauchyBound ρ * (2 * (q : ℝ))) := by
  let M : ℝ≥0 := ⟨kapaevMixedCauchyBound ρ, kapaevMixedCauchyBound_nonneg h.positiveRadius⟩
  have hM : M * (2 * q) < 1 := by exact_mod_cast hSmall
  have hMC : (M : ℝ) = kapaevMixedCauchyBound ρ := rfl
  have hB (u : KapaevMixedMatrixDensity) :
      ‖mulKapaevMixedMatrixJump u w hw‖ ≤ (↑(2 * q) : ℝ) * ‖u‖ := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using norm_mulKapaevMixedMatrixJump_le u w hw
  have H := existsUnique_contour_small_norm_correction
    (kapaevMixedMatrixBoundary h false) (fun u => mulKapaevMixedMatrixJump u w hw) w hM
    (kapaevMixedMatrixBoundary_sub h) (fun u v => mulKapaevMixedMatrixJump_sub u v w hw)
    (norm_kapaevMixedMatrixBoundary_lower_le h) hB
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, hMC] using H

/-- The complete upper and lower matrix traces exhibit the original restored physical jump. -/
theorem kapaevMixedMatrixCorrection_jump {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (u w : KapaevMixedMatrixDensity) {q : ℝ≥0} (hw : ∀ i j, KapaevMixedJumpBound (w i j) q)
    (hu : u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw)) :
    kapaevMixedMatrixBoundary h true (w + mulKapaevMixedMatrixJump u w hw) =
      u + kapaevMixedMatrixPhysicalDensity h (w + mulKapaevMixedMatrixJump u w hw) := by
  let p := w + mulKapaevMixedMatrixJump u w hw
  have hJump : kapaevMixedMatrixBoundary h true p - kapaevMixedMatrixBoundary h false p =
      kapaevMixedMatrixPhysicalDensity h p := by
    funext i j
    exact kapaevMixedCauchyBoundary_jump h (p i j)
  calc
    _ = kapaevMixedMatrixPhysicalDensity h p + kapaevMixedMatrixBoundary h false p :=
      sub_eq_iff_eq_add.mp hJump
    _ = _ := by rw [← hu, add_comm]

end WP.Analysis.PainleveKapaevSaddleActual
