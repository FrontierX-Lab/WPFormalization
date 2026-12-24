import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedAnalyticCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedSaddleMatrixJump
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevInverseCircleJumpDensity

/-! The variable saddle jump belongs to the actual small-norm contour spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory PainleveKapaevActual PainleveInfinityActual
open scoped NNReal Matrix.Norms.Elementwise Topology

/-- The physical saddle jump with its exact variable matrix and one analytic half-phase removed. -/
def kapaevVariableSaddleResidualEntry (a : ℝ) (σ : ℂ) (i j : Fin 2) (q : ℝ) : ℂ :=
  (σ / 2 * kapaevVariableSaddleMatrix a q i j) * kapaevSaddleHalfPhase a q

private lemma measurable_kapaevVariableSaddleResidualEntry (a : ℝ) (σ : ℂ) (i j : Fin 2) :
    Measurable (kapaevVariableSaddleResidualEntry a σ i j) := by
  have hS := (saddleContour_continuous a).measurable
  have hP : Measurable (kapaevSaddleHalfPhase a) := by
    unfold kapaevSaddleHalfPhase kapaevG
    fun_prop
  unfold kapaevVariableSaddleResidualEntry kapaevVariableSaddleMatrix branchRoot
  fin_cases i <;> fin_cases j <;>
    simp only [one_div, Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_neg, mul_one, neg_mul,
      measurable_neg_iff] <;> fun_prop

private lemma norm_saddleContourDeriv_ge_linear {a : ℝ} (ha : 0 < a) (q : ℝ) :
    3 * a * (1 + |q|) ≤ ‖saddleContourDeriv a q‖ := by
  have him : (saddleContourDeriv a q).im = -6 * a * (saddleP q + q * saddlePDeriv q) := by
    simp [saddleContourDeriv, saddleV, Complex.mul_im, Complex.mul_re]
    ring
  have hP : 1 + |q| ≤ 2 * (saddleP q + q * saddlePDeriv q) := by
    linarith only [saddleP_ge_one q, abs_le_saddleP q, saddlePDeriv_mul_nonneg q]
  have hScale := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 3 * a)
  have hBound : 3 * a * (1 + |q|) ≤ -(saddleContourDeriv a q).im := by
    rw [him]
    linarith only [hScale]
  exact hBound.trans ((neg_le_abs _).trans (abs_im_le_norm _))

private lemma kapaevVariableSaddleResidualEntry_memLp {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2) :
    MemLp (kapaevVariableSaddleResidualEntry a σ i j) 2 (volume : Measure ℝ) := by
  have hL := (kapaevSaddleTangentHalfPhase_memLp ha).norm.const_mul (3 * ‖σ‖ / 2)
  refine hL.mono' (measurable_kapaevVariableSaddleResidualEntry a σ i j).aestronglyMeasurable ?_
  apply ae_of_all
  intro q
  have hNorm := (Matrix.norm_entry_le_entrywise_sup_norm (kapaevVariableSaddleMatrix a q)
    (i := i) (j := j)).trans (norm_kapaevVariableSaddleMatrix_le ha q)
  have hT := norm_saddleContourDeriv_ge_linear (zero_lt_one.trans_le ha) q
  change ‖(σ / 2 * kapaevVariableSaddleMatrix a q i j) * kapaevSaddleHalfPhase a q‖ ≤ _
  rw [norm_mul, norm_mul, norm_div, Complex.norm_two, norm_mul]
  calc
    _ ≤ ‖σ‖ / 2 * (9 * a * (1 + |q|)) * ‖kapaevSaddleHalfPhase a q‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm (by positivity)) (norm_nonneg _)
    _ = (3 * ‖σ‖ / 2) * (3 * a * (1 + |q|)) * ‖kapaevSaddleHalfPhase a q‖ := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
        (by positivity)

/-- The variable saddle jump in the original square-integrable parameter space. -/
def kapaevVariableSaddleResidualDensity {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) : SaddleMatrixDensity :=
  fun i j => (kapaevVariableSaddleResidualEntry_memLp ha σ i j).toLp _

theorem kapaevVariableSaddleResidualDensity_ae {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2) :
    (kapaevVariableSaddleResidualDensity ha σ i j : ℝ → ℂ) =ᵐ[volume]
      kapaevVariableSaddleResidualEntry a σ i j :=
  (kapaevVariableSaddleResidualEntry_memLp ha σ i j).coeFn_toLp

theorem norm_kapaevVariableSaddleResidualDensity_le {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      ‖kapaevVariableSaddleResidualDensity ha σ i j q‖ ≤ (9 * ‖σ‖) / a := by
  have ha₀ := zero_lt_one.trans_le ha
  have hScale : a ^ 2 ≤ saddleScale a := by
    unfold saddleScale
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr (by linarith only [ha]))
  have hExp : a ^ 2 ≤ Real.exp ((24 / 5 : ℝ) * saddleScale a) :=
    (by linarith only [hScale, saddleScale_pos ha₀] :
      a ^ 2 ≤ (24 / 5 : ℝ) * saddleScale a + 1).trans (Real.add_one_le_exp _)
  have hInv : Real.exp (-(24 / 5 : ℝ) * saddleScale a) ≤ (a ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (sq_pos_of_pos ha₀) hExp
  filter_upwards [kapaevVariableSaddleResidualDensity_ae ha σ i j] with q hq
  have hE := norm_kapaevSaddleHalfPhase_one_add_abs_le ha q
  have hNorm := (Matrix.norm_entry_le_entrywise_sup_norm (kapaevVariableSaddleMatrix a q)
    (i := i) (j := j)).trans (norm_kapaevVariableSaddleMatrix_le ha q)
  rw [hq, kapaevVariableSaddleResidualEntry, norm_mul, norm_mul, norm_div, Complex.norm_two]
  calc
    _ ≤ ‖σ‖ / 2 * (9 * a * (1 + |q|)) * ‖kapaevSaddleHalfPhase a q‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm (by positivity)) (norm_nonneg _)
    _ = (‖σ‖ / 2 * (9 * a)) * ((1 + |q|) * ‖kapaevSaddleHalfPhase a q‖) := by ring
    _ ≤ (9 * ‖σ‖ * a) * Real.exp (-(24 / 5 : ℝ) * saddleScale a) :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by ring)
    _ ≤ (9 * ‖σ‖ * a) * (a ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by field_simp [ha₀.ne']

/-- The variable saddle jump and inverse circle match, with the shifted exterior ray data. -/
def kapaevVariableMixedResidualDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (DPos DNeg : Mat2) : KapaevMixedMatrixDensity := fun i j =>
  let w := (kapaevActualMixedResidualDensity h 0 DPos DNeg i j).1
  ((kapaevInverseCircleResidualDensity h 0 i j, w.2),
    kapaevVariableSaddleResidualDensity h.large σ i j)

theorem kapaevVariableMixedResidualDensity_saddle_restore_ae {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ : ℂ) (DPos DNeg : Mat2) (i j : Fin 2) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      (kapaevMixedPhysicalDensity h (kapaevVariableMixedResidualDensity h σ DPos DNeg i j)).2 q =
        (σ / 2 * kapaevVariableSaddleMatrix a q i j) * saddleJumpExponential a q := by
  filter_upwards [kapaevMixedPhysicalDensity_saddle_ae h
      (kapaevVariableMixedResidualDensity h σ DPos DNeg i j),
    kapaevVariableSaddleResidualDensity_ae h.large σ i j] with q hq hD
  rw [hq]
  change kapaevVariableSaddleResidualDensity h.large σ i j q * kapaevSaddleHalfPhase a q = _
  rw [hD, kapaevVariableSaddleResidualEntry, mul_assoc, ← pow_two,
    kapaevSaddleHalfPhase_sq]

theorem eventually_kapaevVariableMixedResidualDensity_small {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (σ : ℂ) (DPos DNeg : Mat2) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      kapaevMixedCauchyBound ρ * (2 * (q : ℝ)) < 1 ∧
        ∀ i j, KapaevMixedJumpBound (kapaevVariableMixedResidualDensity h σ DPos DNeg i j) q := by
  let M := kapaevMixedCauchyBound ρ
  have hM : 0 ≤ M := kapaevMixedCauchyBound_nonneg hρ
  let Q : ℝ := (4 * (1 + M))⁻¹
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let p : ℝ≥0 := ⟨Q, hQ.le⟩
  have hSmallP : M * (2 * (p : ℝ)) < 1 := by
    change M * (2 * Q) < 1
    dsimp only [Q]
    rw [← div_eq_mul_inv 2, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 4 * (1 + M))).mpr
    nlinarith only [hM]
  filter_upwards [eventually_actualMixedResidualDensity_small hρ hρ₁ 0 DPos DNeg,
    eventually_ge_atTop ((9 * ‖σ‖) / Q)] with a ha haQ
  obtain ⟨h, q, hq, hw⟩ := ha
  let b := max p q
  have hb : M * (2 * (b : ℝ)) < 1 := by
    dsimp only [b]
    rcases le_total p q with hP | hQ'
    · simpa only [max_eq_right hP] using hq
    · simpa only [max_eq_left hQ'] using hSmallP
  have hPq : (p : ℝ) ≤ b := NNReal.coe_le_coe.mpr (le_max_left p q)
  have hQb : (q : ℝ) ≤ b := NNReal.coe_le_coe.mpr (le_max_right p q)
  have haBound : (9 * ‖σ‖) / a ≤ Q := (div_le_iff₀ h.positiveScale).mpr (by
    have hProd := (div_le_iff₀ hQ).mp haQ
    linarith only [hProd])
  refine ⟨h, b, hb, fun i j => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact (norm_kapaevInverseCircleResidualDensity_le h 0
      (fun k l => (hw k l).turning.circle) i j).mono fun _ h => h.trans hQb
  · exact (hw i j).turning.positive.mono fun _ h => h.trans hQb
  · exact (hw i j).turning.negative.mono fun _ h => h.trans hQb
  · exact (norm_kapaevVariableSaddleResidualDensity_le h.large σ i j).mono
      fun _ hNorm => (hNorm.trans haBound).trans hPq

end WP.Analysis.PainleveKapaevSaddleActual
