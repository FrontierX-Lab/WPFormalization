import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedReflectedReference
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevTwoReconstructionCoefficient
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedHamiltonian

/-! The two actual ordered frames read one correction and its reflected coefficient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveInfinityActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology ComplexConjugate

private theorem reflection_on_real_cpow {z : ℂ} (hz : z.arg ≠ Real.pi) (s : ℝ) :
    (conj z) ^ (s : ℂ) = conj (z ^ (s : ℂ)) := by
  simpa only [conj_ofReal] using Complex.conj_cpow z (s : ℂ) hz

private theorem bareFrame_reflection {a : ℝ} {z : ℂ} (hz : 0 < (z + 2 * (a : ℂ)).re) :
    (kapaevFiveComponentBareFrame a (conj z)).map conj = kapaevFiveComponentBareFrame a z := by
  let w := z + 2 * (a : ℂ)
  have hw : w.arg ≠ Real.pi := fun h => (arg_eq_pi_iff.mp h).1.not_gt hz
  have hAdd : conj z + 2 * (a : ℂ) = conj w := by
    simp only [w, map_add, map_mul, map_ofNat, conj_ofReal]
  have hQuarter : branchQuarter (conj w) = conj (branchQuarter w) := by
    simpa only [branchQuarter, ofReal_div, ofReal_one, ofReal_ofNat] using
      reflection_on_real_cpow hw (1 / 4)
  have hRoot : branchRoot (conj w) = conj (branchRoot w) := by
    simpa only [branchRoot, ofReal_div, ofReal_one, ofReal_ofNat] using
      reflection_on_real_cpow hw (1 / 2)
  have hGauge : (branchGauge (conj w)).map conj = branchGauge w := by
    unfold branchGauge
    rw [Matrix.map_mul (f := conj), hQuarter]
    have hU : infinityUnit.map conj = infinityUnit := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [infinityUnit, Matrix.smul_apply, smul_eq_mul]
    rw [hU]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hPhase : kapaevG a (conj z) = conj (kapaevG a z) := by
    rw [kapaevG_root_form, kapaevG_root_form, hAdd, hRoot]
    simp only [map_sub, map_mul, map_pow, map_div₀, map_ofNat, conj_ofReal]
    rfl
  have hDiagonal (p : ℂ) : (phaseDiagonal (conj p)).map conj = phaseDiagonal p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseDiagonal, Complex.exp_conj]
    rw [← map_neg, Complex.exp_conj, conj_conj]
  rw [kapaevFiveComponentBareFrame, kapaevFiveComponentBareFrame, Matrix.map_mul (f := conj),
    hAdd, hGauge, hPhase, hDiagonal]

private lemma reflected_ray (r : ℝ) :
    spectralConeRay r (-(Real.pi / 5)) = conj (spectralConeRay r (Real.pi / 5)) := by
  rw [spectralConeRay, spectralConeRay, map_mul, conj_ofReal, ← exp_conj, map_mul,
    conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]

private theorem continuous_matrix_conj : Continuous (fun M : Mat2 => M.map conj) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun M : Mat2 => conj (M i j))
  exact Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i))

private theorem conj_map_one_mat : (1 : Mat2).map conj = 1 :=
  Matrix.map_one conj (map_zero _) (map_one _)

/-- The two actual Hamiltonians also reflect along the same physical ray. -/
theorem eventually_actualKapaevOrdered_hamiltonian_conj : ∀ᶠ a : ℝ in atTop,
    let x := kapaevOrderedDeformation a
    conj (actualKapaevH 0 x) = actualKapaevH (-1) x := by
  filter_upwards [eventually_actualKapaevOrderedY_conj, eventually_actualKapaevOrdered_derivative_conj]
    with a hY hD
  let x := kapaevOrderedDeformation a
  have hx : conj x = x := by
    simp only [x, kapaevOrderedDeformation, map_neg, map_mul, map_pow, map_ofNat, conj_ofReal]
  have hy : conj (actualKapaevY 0 x) = actualKapaevY (-1) x := by rw [hY, conj_conj]
  have hd : conj (deriv (actualKapaevY 0) x) = deriv (actualKapaevY (-1)) x := by rw [hD, conj_conj]
  change conj (actualKapaevH 0 x) = actualKapaevH (-1) x
  unfold actualKapaevH
  simp only [map_sub, map_div₀, map_pow, map_ofNat, map_mul, hx, hy, hd]

/-- The actual ordered scalar coefficient reads the original correction minus its reflection. -/
theorem actualOrderedCoefficient_eq_reflected_correction {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentMatrixDensity ρ)
    (hx : let x := kapaevOrderedDeformation a; x ∈ actualKapaevRegularSet 0 ∧
      x ∈ actualKapaevRegularSet (-1))
    (hZero : actualCyclicStokesJump 0 (kapaevOrderedDeformation a) = 1)
    (hFrame : ∀ z : ℂ, let x := kapaevOrderedDeformation a
      (actualLowerEntireMatrix 0 x (conj z)).map conj = actualEntireMatrix (-1) x z)
    (hH : let x := kapaevOrderedDeformation a
      conj (actualKapaevH 0 x) = actualKapaevH (-1) x)
    (hExact : EqOn (actualKapaevDeformedCorrection a ρ (kapaevOrderedDeformation a))
      (kapaevFiveComponentCorrectionMatrix a ρ f) (actualDividedOffSupport a ρ)) :
    let x := kapaevOrderedDeformation a
    let c := 4 * (a : ℂ) ^ 3 - actualKapaevH (-1) x
    let C := kapaevFiveComponentCorrectionCoefficient a ρ f
    let D := C - C.map conj
    ((actualKapaevY 0 x - actualKapaevY (-1) x) -
      (actualKapaevH 0 x - actualKapaevH (-1) x) ^ 2) / 2 = D 0 0 + c * D 1 0 := by
  let x := kapaevOrderedDeformation a
  let Z (r : ℝ) := spectralConeRay r (Real.pi / 5)
  let W (r : ℝ) := spectralConeRay r (-(Real.pi / 5))
  let A := kapaevFiveComponentCorrectionMatrix a ρ f
  let P (r : ℝ) := A (Z r)
  let Q (r : ℝ) := (A (W r)).map conj
  let C := kapaevFiveComponentCorrectionCoefficient a ρ f
  have hZ : Tendsto (fun r => ‖Z r‖) atTop atTop := by
    apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (spectralConeRay_norm hr _).symm
  have hInv : Tendsto (fun r => (Z r)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_inv]
    change Tendsto ((fun t : ℝ => t⁻¹) ∘ fun r => ‖Z r‖) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp hZ
  have hP₁ := tendsto_kapaevFiveComponentCorrectionMatrix_referenceRay_coefficient h f
  have hW := tendsto_kapaevFiveComponentCorrectionMatrix_referenceCos_coefficient h f
    (Real.cos_neg (Real.pi / 5))
  have hQ₁ : Tendsto (fun r => Z r • (Q r - 1)) atTop (𝓝 (C.map conj)) := by
    have hm := continuous_matrix_conj.continuousAt.tendsto.comp hW
    apply hm.congr
    intro r
    ext i j
    simp only [Function.comp_apply, Z, Q, W, A, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Matrix.sub_apply, map_mul, map_sub, reflected_ray, conj_conj]
    have hOne := congrArg (fun M : Mat2 => M i j) conj_map_one_mat
    change conj ((1 : Mat2) i j) = (1 : Mat2) i j at hOne
    rw [hOne]
  have hDiff : Tendsto (fun r => Z r • (P r - Q r)) atTop (𝓝 (C - C.map conj)) := by
    apply (hP₁.sub hQ₁).congr
    intro r
    change Z r • (P r - 1) - Z r • (Q r - 1) = _
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hQLim : Tendsto Q atTop (𝓝 1) := by
    have hNew := (hInv.smul hQ₁).add_const (1 : Mat2)
    rw [zero_smul, zero_add] at hNew
    apply hNew.congr'
    filter_upwards [hZ.eventually_gt_atTop 0] with r hr
    rw [smul_smul, inv_mul_cancel₀ (norm_pos_iff.mp hr), one_smul, sub_add_cancel]
  have hUpper : ∀ᶠ r : ℝ in atTop, P r * kapaevFiveComponentBareFrame a (Z r) =
      upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix 0 x (Z r) := by
    filter_upwards [eventually_actualDividedReferenceRay_off_support h,
      eventually_actualKapaevDeformedCorrection_referenceRay h x] with r hr hR
    exact (congrArg (fun M : Mat2 => M * kapaevFiveComponentBareFrame a (Z r)) (hExact hr)).symm.trans hR
  have hLower : ∀ᶠ r : ℝ in atTop,
      Q r * kapaevFiveComponentBareFrame a (Z r) =
        upperStokes (actualKapaevH (-1) x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix (-1) x (Z r) ∧
        (Q r).det = 1 := by
    filter_upwards [eventually_actualKapaevDeformedCorrection_reflectedReferenceRay h x,
      eventually_gt_atTop (0 : ℝ)] with r hr hr₀
    have hB : 0 < (Z r + 2 * (a : ℂ)).re := by
      have hCos : 0 < Real.cos (Real.pi / 5) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      change 0 < (spectralConeRay r (Real.pi / 5) + 2 * (a : ℂ)).re
      simp [spectralConeRay, Complex.mul_re, Complex.exp_re]
      positivity [h.positiveScale]
    have hM : A (W r) * kapaevFiveComponentBareFrame a (W r) =
        upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix 0 x (W r) := by
      exact (congrArg (fun M : Mat2 => M * kapaevFiveComponentBareFrame a (W r)) (hExact hr.1)).symm.trans hr.2
    have hDet : (A (W r)).det = 1 := (congrArg Matrix.det (hExact hr.1)).symm.trans
      (actualKapaevDeformedCorrection_det h x (actualDividedOffSupport_off_spectral hr.1))
    constructor
    · have hConj := congrArg (fun M : Mat2 => M.map conj) hM
      rw [Matrix.map_mul (f := conj), Matrix.map_mul (f := conj)] at hConj
      have hStokes (s : ℂ) : (upperStokes s).map conj = upperStokes (conj s) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [upperStokes]
      change (A (W r)).map conj * (kapaevFiveComponentBareFrame a (W r)).map conj = _ at hConj
      have hWZ : W r = conj (Z r) := reflected_ray r
      rw [hStokes, map_sub, map_mul, map_pow, map_ofNat, conj_ofReal, hH, hWZ,
        bareFrame_reflection hB, actualEntireMatrix_zero_eq_original_lower hZero, hFrame] at hConj
      simpa only [Q, hWZ, x] using hConj
    · change ((A (W r)).map conj).det = 1
      calc
        _ = conj (A (W r)).det := (RingHom.map_det (starRingEnd ℂ) _).symm
        _ = 1 := by rw [hDet, map_one]
  exact actualKapaevShearedEntireRatio_coefficient_of_matrix_limits hx.1 hx.2 P Q
    (C - C.map conj) hDiff hQLim hUpper hLower

end WP.Analysis.PainleveKapaevSaddleActual
