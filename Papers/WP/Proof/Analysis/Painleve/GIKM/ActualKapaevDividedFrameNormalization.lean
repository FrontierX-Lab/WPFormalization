import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMatchedPhysicalFrame
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevGaugeScaledError
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Identity normalization of the divided original frame on the common spectral ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set Matrix PainleveInfinityActual PainleveVerticalActual
open PainleveSpectralConeActual PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

private lemma phaseDiagonal_zero : phaseDiagonal 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseDiagonal]

private def phaseDiagonalSlope (w : ℂ) : Mat2 :=
  if w = 0 then sigma3 else w⁻¹ • (phaseDiagonal w - 1)

private lemma phaseDiagonalSlope_tendsto :
    Tendsto phaseDiagonalSlope (𝓝 (0 : ℂ)) (𝓝 sigma3) := by
  have hd : HasDerivAt phaseDiagonal sigma3 0 := by
    simpa only [phaseDiagonal_zero, mul_one] using phaseDiagonal_hasDerivAt 0
  rw [nhds_eq_nhdsWithin_sup_nhdsWithin (0 : ℂ) (union_compl_self ({0} : Set ℂ)).symm, tendsto_sup]
  constructor
  · rw [nhdsWithin_singleton]
    have h0 := tendsto_pure_nhds phaseDiagonalSlope (0 : ℂ)
    rw [show phaseDiagonalSlope 0 = sigma3 by simp [phaseDiagonalSlope]] at h0
    exact h0
  · apply hd.tendsto_slope_zero.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hn : w ≠ 0 := hw
    simp [phaseDiagonalSlope, hn, phaseDiagonal_zero]

private lemma tendsto_phaseDiagonal_scaled {F : ℝ → ℂ} {w : ℝ → ℂ} {c : ℂ}
    (hw : Tendsto w atTop (𝓝 0)) (hF : Tendsto (fun t => F t * w t) atTop (𝓝 c)) :
    Tendsto (fun t => F t • (phaseDiagonal (w t) - 1)) atTop (𝓝 (c • sigma3)) := by
  apply (hF.smul (phaseDiagonalSlope_tendsto.comp hw)).congr
  intro t
  by_cases ht : w t = 0
  · simp [ht, phaseDiagonalSlope, phaseDiagonal_zero]
  · change (F t * w t) • phaseDiagonalSlope (w t) = _
    rw [phaseDiagonalSlope, ite_eq_right ht, smul_smul, mul_assoc, mul_inv_cancel₀ ht, mul_one]

private lemma spectralRay_square_norm_tendsto (θ : ℝ) :
    Tendsto (fun t : ℝ => ‖spectralConeRay (t ^ 2) θ‖) atTop atTop := by
  apply ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop).congr'
  exact Eventually.of_forall fun t => (spectralConeRay_norm (sq_nonneg t) θ).symm

private lemma tendsto_normalized_scaled_of_bound {N : ℂ → Mat2} {H : ℂ} {θ C T : ℝ}
    (hb : ∀ r ≥ T, ‖N (spectralConeRay r θ) -
      (1 - (branchRoot (spectralConeRay r θ))⁻¹ • (H • sigma3))‖ ≤ C * r ^ (-1 : ℝ)) :
    Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) θ
      branchRoot z • (N z - 1)) atTop (𝓝 ((-H) • sigma3)) := by
  let z (t : ℝ) := spectralConeRay (t ^ 2) θ
  let B : Mat2 := (-H) • sigma3
  change Tendsto _ atTop (𝓝 B)
  rw [← tendsto_sub_nhds_zero_iff]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hR : Tendsto (fun t : ℝ => C * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hR
  filter_upwards [(tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).eventually_ge_atTop T,
    eventually_gt_atTop (0 : ℝ)] with t ht ht0
  have hz : ‖z t‖ = t ^ 2 := spectralConeRay_norm (sq_nonneg t) θ
  have hz₀ : z t ≠ 0 := norm_pos_iff.mp (by rw [hz]; positivity)
  have hv := branchRoot_ne_zero hz₀
  have hroot : ‖branchRoot (z t)‖ = t := by
    have hsq : ‖branchRoot (z t)‖ ^ 2 = t ^ 2 := by rw [← norm_pow, branchRoot_sq, hz]
    nlinarith only [hsq, norm_nonneg (branchRoot (z t)), ht0]
  have hE : branchRoot (z t) • (N (z t) - 1) - B =
      branchRoot (z t) • (N (z t) -
        (1 - (branchRoot (z t))⁻¹ • (H • sigma3))) := by
    simp only [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hv, one_mul, B, neg_smul]
    abel
  change ‖branchRoot (z t) • (N (z t) - 1) - B‖ ≤ C * t⁻¹
  rw [hE, norm_smul, hroot]
  apply (mul_le_mul_of_nonneg_left (hb (t ^ 2) ht) ht0.le).trans_eq
  rw [Real.rpow_neg_one]
  field_simp [ht0.ne']

/-- The first coefficient of the original upper Lax solution on an interior ray. -/
theorem tendsto_original_normalized_scaled {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) {δ θ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 5) (hθ : θ ∈ Icc δ (2 * Real.pi / 5 - δ)) :
    Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) θ
      branchRoot z • (actualUpperSpectralNormalization k x z - 1)) atTop
      (𝓝 ((-actualKapaevH k x) • sigma3)) := by
  obtain ⟨C, T, _, _, hb⟩ := actual_spectral_closed_cone_first_precision k hx hδ hδπ
  exact tendsto_normalized_scaled_of_bound fun r hr => (hb r hr θ hθ).1

/-- The first coefficient of the original lower Lax solution on an interior ray. -/
theorem tendsto_original_lower_normalized_scaled {k : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) {δ θ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 5) (hθ : θ ∈ Icc δ (2 * Real.pi / 5 - δ)) :
    Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) (-θ)
      branchRoot z • (actualLowerSpectralNormalization k x z - 1)) atTop
      (𝓝 ((-actualKapaevH k x) • sigma3)) := by
  obtain ⟨C, T, _, _, hb⟩ := actual_spectral_closed_cone_first_precision k hx hδ hδπ
  exact tendsto_normalized_scaled_of_bound fun r hr => (hb r hr θ hθ).2

private def leftQuarterLimit (q : ℂ) : Mat2 := !![1, 0; 0, q]
private def rightQuarterLimit (q : ℂ) : Mat2 := !![q, 0; 0, 1]

private lemma leftQuarterLimit_continuous : Continuous leftQuarterLimit := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  all_goals first | exact continuous_const | exact continuous_id

private lemma rightQuarterLimit_continuous : Continuous rightQuarterLimit := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  all_goals first | exact continuous_const | exact continuous_id

private lemma upperQuarterLimit_identity (c : ℂ) :
    1 + leftQuarterLimit 0 * infinityUnit * (c • sigma3) * infinityUnit * rightQuarterLimit 0 =
      upperStokes c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftQuarterLimit, rightQuarterLimit, infinityUnit, sigma3, upperStokes]
  field_simp [sqrtTwo_ne_zero]
  linear_combination -c * sqrtTwo_sq

private lemma gauge_scaled_sub_one {z : ℂ} (hz : z ≠ 0) (A : Mat2) :
    branchGauge z * A * branchGaugeInv z =
      1 + leftQuarterLimit (branchRoot z)⁻¹ * infinityUnit *
        (branchRoot z • (A - 1)) * infinityUnit * rightQuarterLimit (branchRoot z)⁻¹ := by
  let b := branchQuarter z
  have hb' : branchQuarter z ≠ 0 := branchQuarter_ne_zero hz
  have hb : b ≠ 0 := hb'
  have hL : leftQuarterLimit (branchRoot z)⁻¹ * infinityUnit = b⁻¹ • branchGauge z := by
    rw [← branchQuarter_sq z, branchGauge, ← Matrix.smul_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [leftQuarterLimit, b, hb', pow_two]
  have hR : infinityUnit * rightQuarterLimit (branchRoot z)⁻¹ = b⁻¹ • branchGaugeInv z := by
    rw [← branchQuarter_sq z, branchGaugeInv, ← Matrix.mul_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rightQuarterLimit, b, hb', pow_two]
  calc
    _ = 1 + branchGauge z * (A - 1) * branchGaugeInv z := by
      rw [mul_sub, sub_mul, mul_one, (branchGauge_inverse hz).2]
      abel
    _ = 1 + (b⁻¹ • branchGauge z) * (branchRoot z • (A - 1)) *
        (b⁻¹ • branchGaugeInv z) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← branchQuarter_sq z]
      have hf : b⁻¹ * (b ^ 2 * b⁻¹) = 1 := by field_simp
      change _ = 1 + (b⁻¹ * (b ^ 2 * b⁻¹)) •
        (branchGauge z * (A - 1) * branchGaugeInv z)
      rw [hf, one_smul]
    _ = _ := by rw [← hL, ← hR]; simp only [mul_assoc]

private lemma gauge_reverseShift {z u : ℂ} (hz : z ≠ 0) (hu : u ≠ 0) :
    branchGauge z * branchGaugeInv u =
      infinityUnit * (branchGaugeInv z * branchGauge u).adjugate * infinityUnit := by
  let A := branchGaugeInv z * branchGauge u
  let B := branchGaugeInv u * branchGauge z
  have hAB : A * B = 1 := by
    simp only [A, B, mul_assoc]
    rw [← mul_assoc (branchGauge u), (branchGauge_inverse hu).2, one_mul,
      (branchGauge_inverse hz).1]
  have hD : A.det = 1 := by
    have h := congrArg Matrix.det (branchGauge_inverse hz).1
    rw [Matrix.det_mul, branchGauge_det hz, Matrix.det_one] at h
    have hi : (branchGaugeInv z).det = -1 := by linear_combination -h
    change (branchGaugeInv z * branchGauge u).det = 1
    rw [Matrix.det_mul, hi, branchGauge_det hu]
    norm_num
  have hAdj : A.adjugate = B := by
    calc
      _ = A.adjugate * (A * B) := by rw [hAB, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, hD, one_smul, one_mul]
  rw [hAdj]
  dsimp only [B, branchGauge, branchGaugeInv]
  simp only [mul_assoc]
  rw [← mul_assoc infinityUnit infinityUnit, infinityUnit_mul_self, one_mul]
  simp only [one_mul, mul_one, ← mul_assoc infinityUnit infinityUnit, infinityUnit_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma phaseDiagonal_add (w u : ℂ) :
    phaseDiagonal w * phaseDiagonal u = phaseDiagonal (w + u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add, mul_comm]

private lemma upperStokes_neg_mul (c : ℂ) : upperStokes (-c) * upperStokes c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes, Matrix.mul_apply, Fin.sum_univ_two]

private lemma originalDividedRay_gauge_identity (a ρ : ℝ) (x z : ℂ) (F : Mat2)
    (hz : z ≠ 0) (hu : z + 2 * (a : ℂ) ≠ 0)
    (hM : actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentBareFrame a z =
      upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * F) :
    let u := z + 2 * (a : ℂ)
    let g := kapaevG a z
    let N := branchGaugeInv z * F * phaseDiagonal (-infinityTheta x z)
    let P := phaseDiagonal (infinityTheta x z - g)
    let H := actualKapaevH 0 x
    upperStokes (H - 4 * (a : ℂ) ^ 3) *
      ((branchGauge z * (N * P) * branchGaugeInv z) * (branchGauge z * branchGaugeInv u)) =
        actualKapaevDeformedCorrection a ρ x z := by
  intro u g N P H
  have hCi : kapaevFiveComponentBareFrame a z * (phaseDiagonal (-g) * branchGaugeInv u) = 1 := by
    change (branchGauge u * phaseDiagonal g) * (phaseDiagonal (-g) * branchGaugeInv u) = 1
    rw [mul_assoc, ← mul_assoc (phaseDiagonal _), (phaseDiagonal_inverse _).1, one_mul,
      (branchGauge_inverse hu).2]
  calc
    _ = upperStokes (H - 4 * (a : ℂ) ^ 3) * (branchGauge z * N * P * branchGaugeInv u) := by
      simp only [mul_assoc]
      rw [← mul_assoc (branchGaugeInv z), (branchGauge_inverse hz).1, one_mul]
    _ = upperStokes (H - 4 * (a : ℂ) ^ 3) * (F *
        (phaseDiagonal (-g) * branchGaugeInv u)) := by
      dsimp only [N, P]
      simp only [mul_assoc]
      rw [← mul_assoc (branchGauge z), (branchGauge_inverse hz).2, one_mul,
        ← mul_assoc (phaseDiagonal (-infinityTheta x z)), phaseDiagonal_add,
        show -infinityTheta x z + (infinityTheta x z - g) = -g by ring]
    _ = (actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentBareFrame a z) *
        (phaseDiagonal (-g) * branchGaugeInv u) := by rw [hM, mul_assoc]
    _ = _ := by rw [mul_assoc, hCi, mul_one]

private lemma originalDividedReference_gauge_identity (a ρ : ℝ) (x z : ℂ)
    (hz : z ≠ 0) (hu : z + 2 * (a : ℂ) ≠ 0)
    (hM : actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentBareFrame a z =
      upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix 0 x z) :
    let u := z + 2 * (a : ℂ)
    let g := kapaevG a z
    let N := actualUpperSpectralNormalization 0 x z
    let P := phaseDiagonal (infinityTheta x z - g)
    let H := actualKapaevH 0 x
    upperStokes (H - 4 * (a : ℂ) ^ 3) *
      ((branchGauge z * (N * P) * branchGaugeInv z) * (branchGauge z * branchGaugeInv u)) =
        actualKapaevDeformedCorrection a ρ x z :=
  originalDividedRay_gauge_identity a ρ x z (actualEntireMatrix 0 x z) hz hu hM

private lemma tendsto_scaledProduct_sub_one {v : ℝ → ℂ} {N P : ℝ → Mat2} {d e : ℂ}
    (hN : Tendsto (fun t => v t • (N t - 1)) atTop (𝓝 (d • sigma3)))
    (hP : Tendsto P atTop (𝓝 1))
    (hScaledP : Tendsto (fun t => v t • (P t - 1)) atTop (𝓝 (e • sigma3))) :
    Tendsto (fun t => v t • (N t * P t - 1)) atTop (𝓝 ((d + e) • sigma3)) := by
  have hBoth := (hN.mul hP).add hScaledP
  rw [mul_one, ← add_smul] at hBoth
  apply hBoth.congr
  intro t
  rw [Matrix.smul_mul, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel]

private lemma tendsto_branchGauge_diagonal_first {z : ℝ → ℂ} {A : ℝ → Mat2} {c : ℂ}
    (hNorm : Tendsto (fun t => ‖z t‖) atTop atTop)
    (hA : Tendsto (fun t => branchRoot (z t) • (A t - 1)) atTop (𝓝 (c • sigma3))) :
    Tendsto (fun t => branchGauge (z t) * A t * branchGaugeInv (z t)) atTop (𝓝 (upperStokes c)) := by
  have hRoot := tendsto_branchRoot_inverse_of_tendsto_norm hNorm
  have hL := leftQuarterLimit_continuous.continuousAt.tendsto.comp hRoot
  have hR := rightQuarterLimit_continuous.continuousAt.tendsto.comp hRoot
  have h := ((((hL.mul_const infinityUnit).mul hA).mul_const infinityUnit).mul hR).const_add (1 : Mat2)
  rw [upperQuarterLimit_identity] at h
  apply h.congr'
  filter_upwards [hNorm.eventually_gt_atTop 0] with t ht
  exact (gauge_scaled_sub_one (norm_pos_iff.mp ht) (A t)).symm

private lemma tendsto_gauge_reverseRelative {z u : ℝ → ℂ}
    (hZN : ∀ᶠ t in atTop, z t ≠ 0) (hUN : ∀ᶠ t in atTop, u t ≠ 0)
    (hRel : Tendsto (fun t => branchGaugeInv (z t) * branchGauge (u t)) atTop (𝓝 1)) :
    Tendsto (fun t => branchGauge (z t) * branchGaugeInv (u t)) atTop (𝓝 1) := by
  have hAdj := (continuous_id.matrix_adjugate.tendsto (1 : Mat2)).comp hRel
  have h := (hAdj.const_mul infinityUnit).mul_const infinityUnit
  change Tendsto (fun t => infinityUnit * (branchGaugeInv (z t) * branchGauge (u t)).adjugate *
      infinityUnit) atTop (𝓝 (infinityUnit * (1 : Mat2).adjugate * infinityUnit)) at h
  rw [Matrix.adjugate_one, mul_one, infinityUnit_mul_self] at h
  apply h.congr'
  filter_upwards [hZN, hUN] with t hz hu
  exact (gauge_reverseShift hz hu).symm

private def referenceSpectralPoint (t : ℝ) : ℂ := spectralConeRay (t ^ 2) (Real.pi / 5)
private def referencePhysicalParameter (a : ℝ) : ℂ := -6 * (a : ℂ) ^ 2
private def referencePhysicalShear (a : ℝ) : ℂ :=
  actualKapaevH 0 (referencePhysicalParameter a) - 4 * (a : ℂ) ^ 3
private def referencePhaseDifference (a t : ℝ) : ℂ :=
  infinityTheta (referencePhysicalParameter a) (referenceSpectralPoint t) -
    kapaevG a (referenceSpectralPoint t)
private def referenceNormalizedProduct (a t : ℝ) : Mat2 :=
  actualUpperSpectralNormalization 0 (referencePhysicalParameter a) (referenceSpectralPoint t) *
    phaseDiagonal (referencePhaseDifference a t)
private def referenceConjugatedProduct (a t : ℝ) : Mat2 :=
  branchGauge (referenceSpectralPoint t) * referenceNormalizedProduct a t *
    branchGaugeInv (referenceSpectralPoint t)
private def referenceReverseShift (a t : ℝ) : Mat2 :=
  branchGauge (referenceSpectralPoint t) * branchGaugeInv (referenceSpectralPoint t + 2 * (a : ℂ))
private def referenceDividedFrame (a t : ℝ) : Mat2 :=
  upperStokes (referencePhysicalShear a) * (referenceConjugatedProduct a t * referenceReverseShift a t)

private lemma referenceAngle_mem : Real.pi / 5 ∈ Ioo (-Real.pi) Real.pi := by
  constructor <;> linarith [Real.pi_pos]

private lemma referenceNorm_tendsto :
    Tendsto (fun t : ℝ => ‖referenceSpectralPoint t‖) atTop atTop :=
  spectralRay_square_norm_tendsto (Real.pi / 5)

private lemma eventually_referenceSpectralPoint_ne : ∀ᶠ t in atTop, referenceSpectralPoint t ≠ 0 :=
  (referenceNorm_tendsto.eventually_gt_atTop 0).mono fun _ ht => norm_pos_iff.mp ht

private lemma eventually_referenceShiftedPoint_ne (a : ℝ) :
    ∀ᶠ t in atTop, referenceSpectralPoint t + 2 * (a : ℂ) ≠ 0 := by
  filter_upwards [referenceNorm_tendsto.eventually_gt_atTop ‖2 * (a : ℂ)‖] with t ht
  intro he
  have hh := eq_neg_of_add_eq_zero_left he
  rw [hh, norm_neg] at ht
  exact (lt_irrefl _ ht)

private lemma referencePhaseDifference_tendsto (a : ℝ) :
    Tendsto (referencePhaseDifference a) atTop (𝓝 0) := by
  have hL := (kapaevG_sub_infinityTheta_spectralRay_tendsto a referenceAngle_mem).neg
  rw [neg_zero] at hL
  exact hL.congr (fun _ => neg_sub _ _)

private lemma referencePhaseDifference_scaled_tendsto (a : ℝ) :
    Tendsto (fun t => branchRoot (referenceSpectralPoint t) * referencePhaseDifference a t) atTop
      (𝓝 (4 * (a : ℂ) ^ 3)) := by
  have hL := (kapaevG_sub_infinityTheta_spectralRay_firstCoefficient a referenceAngle_mem).neg
  rw [neg_neg] at hL
  exact hL.congr (fun t => by simp only [referenceSpectralPoint, referencePhaseDifference,
    referencePhysicalParameter, ← mul_neg, neg_sub])

private lemma referenceNormalizedProduct_scaled_tendsto (a : ℝ)
    (hx : referencePhysicalParameter a ∈ actualKapaevRegularSet 0) :
    Tendsto (fun t => branchRoot (referenceSpectralPoint t) • (referenceNormalizedProduct a t - 1))
      atTop (𝓝 ((-referencePhysicalShear a) • sigma3)) := by
  have hδ : 0 < Real.pi / 10 := by positivity
  have hδπ : Real.pi / 10 < Real.pi / 5 := by linarith [Real.pi_pos]
  have hθ : Real.pi / 5 ∈ Icc (Real.pi / 10) (2 * Real.pi / 5 - Real.pi / 10) := by
    constructor <;> linarith [Real.pi_pos]
  have hN := tendsto_original_normalized_scaled hx hδ hδπ hθ
  have hW := referencePhaseDifference_tendsto a
  have hP : Tendsto (fun t => phaseDiagonal (referencePhaseDifference a t)) atTop (𝓝 1) := by
    rw [← phaseDiagonal_zero]
    exact (phaseDiagonal_hasDerivAt 0).continuousAt.tendsto.comp hW
  have hVP := tendsto_phaseDiagonal_scaled hW (referencePhaseDifference_scaled_tendsto a)
  have hBoth := tendsto_scaledProduct_sub_one hN hP hVP
  rw [neg_add_eq_sub] at hBoth
  have he : 4 * (a : ℂ) ^ 3 - actualKapaevH 0 (referencePhysicalParameter a) =
      -referencePhysicalShear a := by simp [referencePhysicalShear]
  rw [he] at hBoth
  exact hBoth

private lemma referenceConjugatedProduct_tendsto (a : ℝ)
    (hx : referencePhysicalParameter a ∈ actualKapaevRegularSet 0) :
    Tendsto (referenceConjugatedProduct a) atTop (𝓝 (upperStokes (-referencePhysicalShear a))) :=
  tendsto_branchGauge_diagonal_first referenceNorm_tendsto (referenceNormalizedProduct_scaled_tendsto a hx)

private lemma referenceReverseShift_tendsto (a : ℝ) : Tendsto (referenceReverseShift a) atTop (𝓝 1) :=
  tendsto_gauge_reverseRelative eventually_referenceSpectralPoint_ne
    (eventually_referenceShiftedPoint_ne a) (tendsto_kapaevShiftedGauge_relative a referenceAngle_mem)

private lemma referenceDividedFrame_tendsto (a : ℝ)
    (hx : referencePhysicalParameter a ∈ actualKapaevRegularSet 0) :
    Tendsto (referenceDividedFrame a) atTop (𝓝 1) := by
  have h := ((referenceConjugatedProduct_tendsto a hx).mul (referenceReverseShift_tendsto a)).const_mul
    (upperStokes (referencePhysicalShear a))
  rw [mul_one] at h
  have he : upperStokes (referencePhysicalShear a) * upperStokes (-referencePhysicalShear a) = 1 := by
    simpa only [neg_neg] using upperStokes_neg_mul (-referencePhysicalShear a)
  rw [he] at h
  exact h

private def referenceBareMatch (a ρ r : ℝ) : Prop :=
  let z := spectralConeRay r (Real.pi / 5)
  let x := referencePhysicalParameter a
  actualKapaevDeformedCorrection a ρ x z * kapaevFiveComponentBareFrame a z =
    upperStokes (referencePhysicalShear a) * actualEntireMatrix 0 x z

private lemma eventually_referenceBareMatch {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    ∀ᶠ r in atTop, referenceBareMatch a ρ r :=
  eventually_actualKapaevDeformedCorrection_referenceRay h (referencePhysicalParameter a)

private lemma referenceDividedFrame_eq_at {a ρ t : ℝ}
    (hZ : referenceSpectralPoint t ≠ 0)
    (hU : referenceSpectralPoint t + 2 * (a : ℂ) ≠ 0)
    (hM : referenceBareMatch a ρ (t ^ 2)) :
    referenceDividedFrame a t =
      actualKapaevDeformedCorrection a ρ (referencePhysicalParameter a) (referenceSpectralPoint t) :=
  originalDividedReference_gauge_identity a ρ (referencePhysicalParameter a)
    (referenceSpectralPoint t) hZ hU hM

private lemma referenceDividedFrame_eq_actual_eventually {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    ∀ᶠ t in atTop, referenceDividedFrame a t =
      actualKapaevDeformedCorrection a ρ (referencePhysicalParameter a) (referenceSpectralPoint t) := by
  have hM : ∀ᶠ t : ℝ in atTop, referenceBareMatch a ρ (t ^ 2) :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).eventually (eventually_referenceBareMatch h)
  exact ((eventually_referenceSpectralPoint_ne.and (eventually_referenceShiftedPoint_ne a)).and hM).mono
    (fun _ hAll => referenceDividedFrame_eq_at hAll.1.1 hAll.1.2 hAll.2)

/-- On the same reference ray as the Cauchy correction, the divided actual frame tends to one. -/
theorem tendsto_actualKapaevDeformedCorrection_referenceRay {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ)
    (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0) :
    Tendsto (fun t : ℝ => actualKapaevDeformedCorrection a ρ (-6 * (a : ℂ) ^ 2)
      (spectralConeRay (t ^ 2) (Real.pi / 5))) atTop (𝓝 1) :=
  (referenceDividedFrame_tendsto a hx).congr' (referenceDividedFrame_eq_actual_eventually h)

/-- An original divided frame has a finite ray limit whenever the actual outer
Lax member has a finite first normalized coefficient on the same spectral ray. -/
theorem exists_tendsto_actualDividedCorrection_of_first_ray_coefficient {a ρ θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) {F : ℂ → Mat2} {D : Mat2}
    (hMatch : ∀ᶠ t : ℝ in atTop, let z := spectralConeRay (t ^ 2) θ
      actualKapaevDeformedCorrection a ρ (referencePhysicalParameter a) z *
        kapaevFiveComponentBareFrame a z = upperStokes (referencePhysicalShear a) * F z)
    (hFirst : Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) θ
      let N := branchGaugeInv z * F z * phaseDiagonal (-infinityTheta (referencePhysicalParameter a) z)
      branchRoot z • (N - 1)) atTop (𝓝 D)) :
    ∃ L : Mat2, Tendsto (fun t : ℝ => actualKapaevDeformedCorrection a ρ
      (referencePhysicalParameter a) (spectralConeRay (t ^ 2) θ)) atTop (𝓝 L) := by
  let z (t : ℝ) := spectralConeRay (t ^ 2) θ
  let x := referencePhysicalParameter a
  let w (t : ℝ) := infinityTheta x (z t) - kapaevG a (z t)
  let N (t : ℝ) := branchGaugeInv (z t) * F (z t) * phaseDiagonal (-infinityTheta x (z t))
  let P (t : ℝ) := phaseDiagonal (w t)
  let U := upperStokes (referencePhysicalShear a)
  let Q (t : ℝ) := branchGauge (z t) * branchGaugeInv (z t + 2 * (a : ℂ))
  have hNorm := spectralRay_square_norm_tendsto θ
  have hW : Tendsto w atTop (𝓝 0) := by
    have h := (kapaevG_sub_infinityTheta_spectralRay_tendsto a hθ).neg
    rw [neg_zero] at h
    exact h.congr (fun _ => neg_sub _ _)
  have hWs : Tendsto (fun t => branchRoot (z t) * w t) atTop (𝓝 (4 * (a : ℂ) ^ 3)) := by
    have h := (kapaevG_sub_infinityTheta_spectralRay_firstCoefficient a hθ).neg
    rw [neg_neg] at h
    exact h.congr (fun t => by simp only [z, w, x, referencePhysicalParameter, ← mul_neg, neg_sub])
  have hP : Tendsto P atTop (𝓝 1) := by
    rw [← phaseDiagonal_zero]
    exact (phaseDiagonal_hasDerivAt 0).continuousAt.tendsto.comp hW
  have hPN := (hFirst.mul hP).add (tendsto_phaseDiagonal_scaled hW hWs)
  rw [mul_one] at hPN
  have hA : Tendsto (fun t => branchRoot (z t) • (N t * P t - 1)) atTop
      (𝓝 (D + (4 * (a : ℂ) ^ 3) • sigma3)) := by
    apply hPN.congr
    intro t
    change (branchRoot (z t) • (N t - 1)) * P t + branchRoot (z t) • (P t - 1) = _
    rw [Matrix.smul_mul, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel]
  have hRoot := tendsto_branchRoot_inverse_of_tendsto_norm hNorm
  have hL := leftQuarterLimit_continuous.continuousAt.tendsto.comp hRoot
  have hR := rightQuarterLimit_continuous.continuousAt.tendsto.comp hRoot
  have hProd := ((((hL.mul_const infinityUnit).mul hA).mul_const infinityUnit).mul hR).const_add
    (1 : Mat2)
  have hZ : ∀ᶠ t in atTop, z t ≠ 0 :=
    (hNorm.eventually_gt_atTop 0).mono fun _ ht => norm_pos_iff.mp ht
  have hU : ∀ᶠ t in atTop, z t + 2 * (a : ℂ) ≠ 0 := by
    filter_upwards [hNorm.eventually_gt_atTop ‖2 * (a : ℂ)‖] with t ht
    intro he
    have hZ' := eq_neg_of_add_eq_zero_left he
    change ‖z t‖ > _ at ht
    rw [hZ', norm_neg] at ht
    exact (lt_irrefl _ ht)
  have hQ : Tendsto Q atTop (𝓝 1) :=
    tendsto_gauge_reverseRelative hZ hU (tendsto_kapaevShiftedGauge_relative a hθ)
  refine ⟨_, ((hProd.mul hQ).const_mul U).congr' ?_⟩
  filter_upwards [hZ, hU, hMatch] with t hZt hUt hMt
  change U * ((1 + leftQuarterLimit (branchRoot (z t))⁻¹ * infinityUnit *
    (branchRoot (z t) • (N t * P t - 1)) * infinityUnit *
      rightQuarterLimit (branchRoot (z t))⁻¹) * Q t) = _
  rw [← gauge_scaled_sub_one hZt]
  exact originalDividedRay_gauge_identity a ρ x (z t) (F (z t)) hZt hUt hMt

end WP.Analysis.PainleveKapaevSaddleActual
