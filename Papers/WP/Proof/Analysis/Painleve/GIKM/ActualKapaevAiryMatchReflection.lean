import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryPhysicalReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualFiveComponentContourReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevStraightCircleDensity

/-! The literal straight Airy matching matrix and the circle residual reflect in the real axis. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter Matrix MeasureTheory Set ActualAiry PainleveInfinityActual PainleveVerticalActual PainleveKapaevActual
open scoped ComplexConjugate Topology

theorem slitPlane_arg_ne_pi {z : ℂ} (hz : z ∈ slitPlane) : z.arg ≠ Real.pi := by
  intro h
  obtain ⟨hRe, hIm⟩ := arg_eq_pi_iff.mp h
  rcases mem_slitPlane_iff.mp hz with hp | hp
  · exact hRe.not_gt hp
  · exact hp hIm

theorem cpow_real_reflect {z : ℂ} (hz : z.arg ≠ Real.pi) (t : ℝ) :
    (conj z) ^ (t : ℂ) = conj (z ^ (t : ℂ)) := by
  simpa only [conj_ofReal] using Complex.conj_cpow z (t : ℂ) hz

/-- The two original analytic local factors reflect on the entire physical matching disk. -/
theorem kapaevAiryCoordinate_prefactor_conj {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : ‖u‖ < 5 * a) :
    kapaevAiryCoordinate a (conj u) = conj (kapaevAiryCoordinate a u) ∧
      kapaevAiryPrefactorRoot a (conj u) = conj (kapaevAiryPrefactorRoot a u) := by
  let w := 1 - u / (5 * (a : ℂ))
  let Q := w ^ (1 / 3 : ℂ)
  let A := ((6 * a) ^ (1 / 3 : ℝ) : ℝ)
  have h5 : 0 < 5 * a := by positivity
  have hDen : (5 : ℂ) * (a : ℂ) = ((5 * a : ℝ) : ℂ) := by push_cast; rfl
  have hRe : 0 < w.re := by
    change 0 < (1 - u / (5 * (a : ℂ))).re
    rw [hDen, div_eq_mul_inv, ← ofReal_inv, sub_re, one_re, re_mul_ofReal,
      ← div_eq_mul_inv, sub_pos, div_lt_iff₀ h5, one_mul]
    exact (re_le_norm u).trans_lt hu
  have hw : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hRe)
  have hC : (1 - conj u / (5 * (a : ℂ))) ^ (1 / 3 : ℂ) = conj Q := by
    rw [show 1 - conj u / (5 * (a : ℂ)) = conj w by
      simp only [w, map_sub, map_one, map_div₀, map_mul, map_ofNat, conj_ofReal]]
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using cpow_real_reflect
      (slitPlane_arg_ne_pi hw) (1 / 3)
  have hQRe : 0 < Q.re := by
    change 0 < (w ^ (1 / 3 : ℂ)).re
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hw), Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    have hh : (Complex.log w * (1 / 3 : ℂ)).im = w.arg / 3 := by
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num]
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
    rw [hh]
    have hArg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe))
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hArg.1], by linarith [Real.pi_pos, hArg.2]⟩
  have hAQ : (A : ℂ) * Q ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [re_ofReal_mul]
    exact mul_pos (by unfold A; positivity) hQRe
  constructor
  · change (A : ℂ) ^ 2 * conj u * ((1 - conj u / (5 * (a : ℂ))) ^ (1 / 3 : ℂ)) ^ 2 =
      conj ((A : ℂ) ^ 2 * u * Q ^ 2)
    rw [hC]
    simp only [map_mul, map_pow, conj_ofReal]
  · change branchRoot ((A : ℂ) * ((1 - conj u / (5 * (a : ℂ))) ^ (1 / 3 : ℂ))) =
      conj (branchRoot ((A : ℂ) * Q))
    rw [hC, show (A : ℂ) * conj Q = conj ((A : ℂ) * Q) by simp only [map_mul, conj_ofReal]]
    simpa only [branchRoot, ofReal_div, ofReal_one, ofReal_ofNat] using cpow_real_reflect
      (slitPlane_arg_ne_pi hAQ) (1 / 2)

private theorem airyCone_conj_rev {u : ℂ} {j : Fin 4} (hj : u ∈ airyCone j) :
    conj u ∈ airyCone j.rev := by
  fin_cases j <;> simp [airyCone, Fin.rev, conj_re, conj_im] at hj ⊢ <;>
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

private theorem kapaevStraightAiryLocalR_conj {a : ℝ} (ha : 0 < a) {u : ℂ} (hDisk : ‖u‖ < 5 * a)
    {j : Fin 4} (hCone : u ∈ airyCone j) :
    (kapaevStraightAiryLocalR a (conj u)).map conj = kapaevStraightAiryLocalR a u := by
  obtain ⟨hCoord, hPref⟩ := kapaevAiryCoordinate_prefactor_conj ha hDisk
  have hP : (kapaevAiryLocalPrefactor a (conj u)).map conj = kapaevAiryLocalPrefactor a u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kapaevAiryLocalPrefactor, hPref]
  rw [kapaevStraightAiryLocalR_on_cone _ _ (airyCone_conj_rev hCone),
    kapaevStraightAiryLocalR_on_cone _ _ hCone]
  simp only [kapaevStraightAiryExtension, Matrix.map_mul (f := conj), hP, hCoord,
    normalizedAiryRExtension_conj]

theorem branchGaugeInv_conj {u : ℂ} (hu : u ∈ slitPlane) :
    (branchGaugeInv (conj u)).map conj = branchGaugeInv u := by
  have hQ : branchQuarter (conj u) = conj (branchQuarter u) := by
    simpa only [branchQuarter, ofReal_div, ofReal_one, ofReal_ofNat] using cpow_real_reflect
      (slitPlane_arg_ne_pi hu) (1 / 4)
  have hU : infinityUnit.map conj = infinityUnit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [infinityUnit, Matrix.smul_apply, smul_eq_mul]
  unfold branchGaugeInv
  rw [Matrix.map_mul (f := conj), hU, hQ]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem branchGauge_conj {u : ℂ} (hu : u ∈ slitPlane) :
    (branchGauge (conj u)).map conj = branchGauge u := by
  have hQ : branchQuarter (conj u) = conj (branchQuarter u) := by
    simpa only [branchQuarter, ofReal_div, ofReal_one, ofReal_ofNat] using cpow_real_reflect
      (slitPlane_arg_ne_pi hu) (1 / 4)
  have hU : infinityUnit.map conj = infinityUnit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [infinityUnit, Matrix.smul_apply, smul_eq_mul]
  unfold branchGauge
  rw [Matrix.map_mul (f := conj), hU, hQ]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem phaseDiagonal_conj (G : ℂ) : (phaseDiagonal (conj G)).map conj = phaseDiagonal G := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseDiagonal, Complex.exp_conj]
  rw [← map_neg, Complex.exp_conj, conj_conj]

theorem kapaevStraightAiryMatch_conj {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ∈ slitPlane)
    (hDisk : ‖u‖ < 5 * a) (hSector : u ∈ normalizedAiryDomain) :
    (kapaevStraightAiryMatch a (conj u)).map conj = kapaevStraightAiryMatch a u := by
  rw [normalizedAiryDomain_eq] at hSector
  obtain ⟨j, hJ⟩ := mem_iUnion.mp hSector
  let z := u - 2 * (a : ℂ)
  have hG : kapaevG a (conj u - 2 * (a : ℂ)) = conj (kapaevG a z) := by
    have hz : (z + 2 * (a : ℂ)).arg ≠ Real.pi := by
      dsimp [z]
      rw [sub_add_cancel]
      exact slitPlane_arg_ne_pi hu
    have h := kapaevG_conj_of_shift_arg_ne_pi a hz
    simpa only [z, map_sub, map_mul, map_ofNat, conj_ofReal] using h
  dsimp only [kapaevStraightAiryMatch]
  rw [hG, ← map_neg]
  simp only [Matrix.map_mul (f := conj), kapaevStraightAiryLocalR_conj ha hDisk hJ,
    phaseDiagonal_conj, branchGaugeInv_conj hu, z]


private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

private theorem kapaevMatchingCircleDisplacement_conj (R : ℝ) (θ : AddCircle (1 : ℝ)) :
    kapaevMatchingCircleDisplacement R (-θ) = conj (kapaevMatchingCircleDisplacement R θ) := by
  have hDir : fourier 1 (-θ) = conj (fourier 1 θ) := by
    simpa only [fourier_apply, one_zsmul] using (fourier_neg' (n := 1) (x := θ))
  unfold kapaevMatchingCircleDisplacement
  rw [hDir]
  simp only [map_mul, conj_ofReal]

/-- The inverse straight original circle jump reflects with its original orientation. -/
theorem kapaevStraightCircleResidualEntry_conj_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (i j : Fin 2) : ∀ᵐ θ ∂angularMeasure,
      kapaevStraightCircleResidualEntry a ρ i j (-θ) =
        conj (kapaevStraightCircleResidualEntry a ρ i j θ) := by
  have hR := mul_pos h.positiveScale h.positiveRadius
  filter_upwards [ae_kapaevMatchingCircleDisplacement_sector h.positiveScale hR,
    ae_kapaevMatchingCircleDisplacement_straight_sector hR] with θ hSlit hSector
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  have hNorm := norm_kapaevMatchingCircleDisplacement hR.le θ
  have hDisk : ‖u‖ < 5 * a := by
    change ‖u‖ = a * ρ at hNorm
    rw [hNorm]
    have hLe := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
    linarith [h.positiveScale]
  let M := kapaevStraightAiryMatch a u
  have hRef := kapaevStraightAiryMatch_conj h.positiveScale hSlit.1 hDisk hSector
  have hAdj (T : Mat2) : ((T.map conj).adjugate - 1) = (T.adjugate - 1).map conj := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.sub_apply]
  have hInv : (kapaevStraightAiryMatch a (conj u)).adjugate - 1 = (M.adjugate - 1).map conj := by
    have hEQ : kapaevStraightAiryMatch a (conj u) = M.map conj := by
      ext i j
      have k := congrArg (fun T : Mat2 => conj (T i j)) hRef
      simpa only [Matrix.map_apply, conj_conj] using k
    rw [hEQ, hAdj]
  unfold kapaevStraightCircleResidualEntry
  rw [kapaevMatchingCircleDisplacement_conj]
  exact congrArg (fun T : Mat2 => T i j) hInv

end WP.Analysis.PainleveKapaevSaddleActual
