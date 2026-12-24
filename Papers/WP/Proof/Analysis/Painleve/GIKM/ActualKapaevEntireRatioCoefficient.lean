import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevShearedRatioLimit
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeNormalization
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevGaugeScaledError

/-! The actual original entire spectral frames have the sheared ratio coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Filter Set
open PainleveInfinityActual PainleveVerticalActual PainleveSpectralConeActual
open scoped Topology Matrix.Norms.Elementwise

/-- The ratio of the original entire spectral frames after the Hamiltonian normalization. -/
def actualKapaevShearedEntireRatio (k j : ℤ) (x lam : ℂ) : Mat2 :=
  upperStokes (actualKapaevH k x - actualKapaevH j x) *
    (actualEntireMatrix k x lam * actualEntireMatrixInverse j x lam)

private lemma kapaevNormalizedAdjugate_eq {lam : ℂ} (hlam : lam ≠ 0) (j : ℤ) (x : ℂ) :
    (actualUpperSpectralNormalization j x lam).adjugate =
      phaseDiagonal (infinityTheta x lam) * actualEntireMatrixInverse j x lam *
        branchGauge lam := by
  let Q := actualUpperSpectralNormalization j x lam
  let E := phaseDiagonal (infinityTheta x lam)
  let C := E * actualEntireMatrixInverse j x lam * branchGauge lam
  have hI : (branchGaugeInv lam).det = -1 := by
    have h := congrArg Matrix.det (branchGauge_inverse hlam).1
    rw [Matrix.det_mul, branchGauge_det hlam, Matrix.det_one] at h
    linear_combination -h
  have hD : Q.det = 1 := by
    simp only [Q, actualUpperSpectralNormalization, Matrix.det_mul, hI,
      actualEntireMatrix_det, phaseDiagonal_det]
    norm_num
  have hL : C * Q = 1 := by
    simp only [C, Q, actualUpperSpectralNormalization, mul_assoc]
    rw [← mul_assoc (branchGauge lam), (branchGauge_inverse hlam).2, one_mul,
      ← mul_assoc (actualEntireMatrixInverse j x lam), (actualEntireMatrix_inverse j x lam).1,
      one_mul]
    exact (phaseDiagonal_inverse (infinityTheta x lam)).1
  calc
    Q.adjugate = (C * Q) * Q.adjugate := by rw [hL, one_mul]
    _ = C := by rw [mul_assoc, Matrix.mul_adjugate, hD, one_smul, mul_one]

/-- Express the actual ratio diagonal in the original single-branch normalized matrices. -/
theorem actualKapaevShearedEntireRatio_diagonal {lam : ℂ} (hlam : lam ≠ 0) (k j : ℤ) (x : ℂ) :
    actualKapaevShearedEntireRatio k j x lam 0 0 =
      kapaevShearedRatioDiagonal (actualKapaevH k x) (actualKapaevH j x)
        (branchRoot lam)⁻¹ (actualUpperSpectralNormalization k x lam)
        (actualUpperSpectralNormalization j x lam) := by
  rw [← kapaevShearedRatioDiagonal_eq_gauged hlam, kapaevNormalizedAdjugate_eq hlam]
  unfold actualKapaevShearedEntireRatio actualUpperSpectralNormalization
  have hB := (branchGauge_inverse hlam).2
  have hE := (phaseDiagonal_inverse (infinityTheta x lam)).2
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc (branchGauge lam), hB, one_mul]
  rw [← mul_assoc (phaseDiagonal (-infinityTheta x lam)), hE, one_mul, mul_one]

private lemma tendsto_norm_scaled_spectral_jet_error {N : ℝ → Mat2} {φ C : ℝ}
    {k : ℤ} {x : ℂ} (hC : 0 ≤ C)
    (h : ∀ᶠ r : ℝ in atTop,
      ‖N r - printedSecondPolynomial k x (spectralConeRay r φ)‖ ≤ C * r ^ (-3 / 2 : ℝ)) :
    Tendsto (fun r =>
      spectralConeRay r φ • (N r - kapaevPrintedJet (actualKapaevH k x) (actualKapaevY k x)
        (branchRoot (spectralConeRay r φ))⁻¹)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hR : Tendsto (fun r : ℝ => C * r ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with r hr hRpos
  rw [kapaevPrintedJet_eq_original, norm_smul, spectralConeRay_norm hRpos.le]
  refine (mul_le_mul_of_nonneg_left hr hRpos.le).trans_eq ?_
  rw [← mul_left_comm]
  congr 1
  nth_rewrite 1 [← Real.rpow_one r]
  rw [← Real.rpow_add hRpos]
  norm_num

/-- The literal Lax frames at a common spectral ray yield the original first ratio coefficient. -/
theorem tendsto_actualKapaevShearedEntireRatio_diagonal (k j : ℤ) {x : ℂ}
    (hk : x ∈ actualKapaevRegularSet k) (hj : x ∈ actualKapaevRegularSet j) {δ φ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 5) (hφ : φ ∈ Icc δ (2 * Real.pi / 5 - δ)) :
    Tendsto (fun r : ℝ =>
      spectralConeRay r φ * (actualKapaevShearedEntireRatio k j x (spectralConeRay r φ) 0 0 - 1))
      atTop (𝓝 (((actualKapaevY k x - actualKapaevY j x) -
        (actualKapaevH k x - actualKapaevH j x) ^ 2) / 2)) := by
  obtain ⟨Ck, Tk, hCk, _, hPk⟩ := actual_spectral_closed_cone_second_precision k hk hδ hδπ
  obtain ⟨Cj, Tj, hCj, _, hPj⟩ := actual_spectral_closed_cone_second_precision j hj hδ hδπ
  let lam (r : ℝ) := spectralConeRay r φ
  let z (r : ℝ) := (branchRoot (lam r))⁻¹
  have hN : Tendsto (fun r : ℝ => ‖lam r‖) atTop atTop := by
    apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (spectralConeRay_norm hr φ).symm
  have hZ : Tendsto z atTop (𝓝 0) := tendsto_branchRoot_inverse_of_tendsto_norm hN
  have hScale : ∀ᶠ r : ℝ in atTop, lam r * (z r) ^ 2 = 1 := by
    filter_upwards [hN.eventually_gt_atTop (0 : ℝ)] with r hr
    change lam r * ((branchRoot (lam r))⁻¹) ^ 2 = _
    rw [inv_pow, branchRoot_sq, mul_inv_cancel₀ (norm_pos_iff.mp hr)]
  have hK := tendsto_norm_scaled_spectral_jet_error (k := k) (x := x) hCk.le
    ((eventually_ge_atTop Tk).mono fun r hr => (hPk r hr φ hφ).1)
  have hJ := tendsto_norm_scaled_spectral_jet_error (k := j) (x := x) hCj.le
    ((eventually_ge_atTop Tj).mono fun r hr => (hPj r hr φ hφ).1)
  apply (tendsto_kapaevShearedRatioDiagonal_of_precision hZ hScale hK hJ).congr'
  filter_upwards [hN.eventually_gt_atTop (0 : ℝ)] with r hr
  rw [actualKapaevShearedEntireRatio_diagonal (norm_pos_iff.mp hr)]

end WP.Analysis.PainleveKapaevActual
