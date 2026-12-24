import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleJumpDensity

/-! The inverse matching jump on the counterclockwise circle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Matrix Filter MeasureTheory ActualAiry
open PainleveKapaevActual PainleveInfinityActual PainleveCauchyActual
open scoped Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

private lemma det_normalizedAiryRNorm {z : ℂ} (hz : z ≠ 0) :
    (normalizedAiryRNorm z).det = 1 := by
  have hS : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hFront : ((1 / (Real.sqrt 2 : ℂ)) • airyQ).det = -1 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    norm_num [airyQ, div_pow, hS]
  have hQuarter :
      (Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)]).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    change z ^ (-1 / 4 : ℂ) * z ^ (1 / 4 : ℂ) = 1
    rw [← Complex.cpow_add _ _ hz, show (-1 / 4 : ℂ) + (1 / 4 : ℂ) = 0 by ring,
      Complex.cpow_zero]
  have hPhase :
      (Matrix.diagonal ![exp (airySaddlePhase z), exp (-airySaddlePhase z)]).det = 1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    change exp (airySaddlePhase z) * exp (-airySaddlePhase z) = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [normalizedAiryRNorm, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hFront,
    hQuarter, normalizedAiryR_det, hPhase]
  norm_num

private lemma kapaevSaddleOuterGauge_mul_inv {a : ℝ} (ha : 0 < a) (σ : ℂ) {u : ℂ}
    (hu : u ∈ slitPlane) :
    kapaevSaddleOuterGauge a σ u * kapaevSaddleOuterGaugeInv a σ u = 1 := by
  unfold kapaevSaddleOuterGauge kapaevSaddleOuterGaugeInv
  rw [← mul_assoc, mul_assoc (actualSaddleModel a σ _),
    (branchGauge_inverse (slitPlane_ne_zero hu)).2, mul_one,
    (actualSaddleModel_inverse ha σ _).1]

theorem kapaevSaddleOuterGaugeInv_mul {a : ℝ} (ha : 0 < a) (σ : ℂ) {u : ℂ}
    (hu : u ∈ slitPlane) :
    kapaevSaddleOuterGaugeInv a σ u * kapaevSaddleOuterGauge a σ u = 1 := by
  unfold kapaevSaddleOuterGauge kapaevSaddleOuterGaugeInv
  rw [← mul_assoc, mul_assoc (branchGaugeInv u),
    (actualSaddleModel_inverse ha σ _).2, mul_one,
    (branchGauge_inverse (slitPlane_ne_zero hu)).1]

/-- The matching matrix has determinant one away from the Airy sector boundaries. -/
theorem det_kapaevAirySaddlePhysicalMatch {a : ℝ} (ha : 0 < a) (σ : ℂ) {u : ℂ}
    (hu : u ∈ slitPlane) (hSize : ‖u‖ < 5 * a)
    (hSector : kapaevAiryCoordinate a u ∈ normalizedAiryDomain) :
    (kapaevAirySaddlePhysicalMatch a σ u).det = 1 := by
  have hInv := congrArg Matrix.det (kapaevSaddleOuterGauge_mul_inv ha σ hu)
  rw [Matrix.det_mul, Matrix.det_one] at hInv
  rw [kapaevAirySaddlePhysicalMatch_eq ha σ hu, kapaevAirySaddleNormalizedLocalModel_eq ha,
    kapaevAiryNormalizedLocalR_eq ha hu hSize (normalizedAiryDomain_ne_zero hSector),
    Matrix.det_mul, Matrix.det_mul, det_normalizedAiryRNorm (normalizedAiryDomain_ne_zero hSector),
    mul_one, hInv]

private def reverseCircleEntry {E : Type*} [Neg E] (w : Fin 2 → Fin 2 → E)
    (i j : Fin 2) : E :=
  if i = j then w (1 - i) (1 - j) else -w i j

private lemma reverseCircleEntry_sub_one (M : Mat2) (i j : Fin 2) :
    reverseCircleEntry (fun k l => (M - 1 : Mat2) k l) i j = (M.adjugate - 1) i j := by
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> norm_num [reverseCircleEntry, Matrix.sub_apply]

theorem norm_kapaevAdjugateSubOne_entry_le (M : Mat2) (i j : Fin 2) :
    ‖(M.adjugate - 1) i j‖ ≤ ‖M - 1‖ := by
  rw [← reverseCircleEntry_sub_one]
  by_cases hij : i = j
  · simpa only [reverseCircleEntry, ite_eq_left hij] using
      (Matrix.norm_entry_le_entrywise_sup_norm (M - 1) (i := 1 - i) (j := 1 - j))
  · simpa only [reverseCircleEntry, ite_eq_right hij, norm_neg] using
      (Matrix.norm_entry_le_entrywise_sup_norm (M - 1) (i := i) (j := j))

/-- The inverse matching matrix with its identity part removed in angular L². -/
def kapaevInverseCircleResidualDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (σ : ℂ) :
    Fin 2 → Fin 2 → CircleCauchyL2 :=
  reverseCircleEntry (kapaevCircleResidualDensity h σ)

private lemma kapaevInverseCircleResidualDensity_entries_ae {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ : ℂ) (i j : Fin 2) :
    (kapaevInverseCircleResidualDensity h σ i j : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      fun θ => reverseCircleEntry (fun k l => kapaevCircleResidualEntry a ρ σ k l θ) i j := by
  by_cases hij : i = j
  · simpa only [kapaevInverseCircleResidualDensity, reverseCircleEntry, ite_eq_left hij] using
      kapaevCircleResidualDensity_ae h σ (1 - i) (1 - j)
  · simp only [kapaevInverseCircleResidualDensity, reverseCircleEntry, ite_eq_right hij]
    filter_upwards [Lp.coeFn_neg (kapaevCircleResidualDensity h σ i j),
      kapaevCircleResidualDensity_ae h σ i j] with θ hNeg hθ
    rw [hNeg, Pi.neg_apply, hθ]

/-- Almost every angular value gives the inverse of the physical matching matrix. -/
theorem kapaevInverseCircleResidualDensity_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (i j : Fin 2) :
    (kapaevInverseCircleResidualDensity h σ i j : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      fun θ => ((kapaevAirySaddlePhysicalMatch a σ
        (kapaevMatchingCircleDisplacement (a * ρ) θ)).adjugate - 1) i j := by
  filter_upwards [kapaevInverseCircleResidualDensity_entries_ae h σ i j] with θ hθ
  rw [hθ]
  exact reverseCircleEntry_sub_one _ i j

theorem ae_det_kapaevPhysicalCircleMatch {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (σ : ℂ) :
    ∀ᵐ θ ∂angularMeasure,
      (kapaevAirySaddlePhysicalMatch a σ (kapaevMatchingCircleDisplacement (a * ρ) θ)).det = 1 := by
  have ha := h.positiveScale
  have hR : 0 < a * ρ := mul_pos ha h.positiveRadius
  filter_upwards [ae_kapaevMatchingCircleDisplacement_sector ha hR] with θ hθ
  apply det_kapaevAirySaddlePhysicalMatch ha σ hθ.1 _ hθ.2
  rw [norm_kapaevMatchingCircleDisplacement hR.le]
  have hSize : a * ρ ≤ a := (mul_le_mul_of_nonneg_left h.radiusLeOne ha.le).trans_eq (mul_one _)
  linarith only [ha, hSize]

/-- Inversion of a determinant-one two-by-two match preserves the common entry bound. -/
theorem norm_kapaevInverseCircleResidualDensity_le {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ : ℂ) {C : ℝ}
    (hC : ∀ i j, ∀ᵐ θ ∂angularMeasure, ‖kapaevCircleResidualDensity h σ i j θ‖ ≤ C)
    (i j : Fin 2) :
    ∀ᵐ θ ∂angularMeasure, ‖kapaevInverseCircleResidualDensity h σ i j θ‖ ≤ C := by
  by_cases hij : i = j
  · simpa only [kapaevInverseCircleResidualDensity, reverseCircleEntry, ite_eq_left hij] using
      hC (1 - i) (1 - j)
  · simp only [kapaevInverseCircleResidualDensity, reverseCircleEntry, ite_eq_right hij]
    filter_upwards [Lp.coeFn_neg (kapaevCircleResidualDensity h σ i j), hC i j] with θ hNeg hθ
    rwa [hNeg, Pi.neg_apply, norm_neg]

end WP.Analysis.PainleveKapaevSaddleActual
