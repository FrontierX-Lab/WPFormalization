import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalAirySmallness
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevHalfPhase

/-! Exponential estimates for the original exterior-ray jump in the physical gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex PainleveKapaevActual PainleveInfinityActual
open scoped Matrix.Norms.Elementwise

/-- The shifted spectral variable on the actual left exterior ray. -/
def kapaevExteriorDisplacement (a ε r : ℝ) : ℂ :=
  kapaevAiryScaledLeftRay a ε r + 2 * (a : ℂ)

/-- Its magnitude is the original physical radius. -/
theorem norm_kapaevExteriorDisplacement {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 ≤ r) : ‖kapaevExteriorDisplacement a ε r‖ = a * r := by
  have h : kapaevExteriorDisplacement a ε r =
      ((a * r : ℝ) : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2 := by
    unfold kapaevExteriorDisplacement kapaevAiryScaledLeftRay
    push_cast
    ring
  rw [h, norm_mul, norm_kapaevAiryLeftRay_tangent hε, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le hr)]

/-- The shifted original ray stays in the physical left half-plane of the gauge estimate. -/
theorem re_kapaevExteriorDisplacement {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 ≤ r) : (kapaevExteriorDisplacement a ε r).re = -(a * r) / 2 := by
  unfold kapaevExteriorDisplacement
  rw [add_re, kapaevAiryScaledLeftRay_eq ha hr, kapaevAiryLeftRay_re hε,
    Real.sq_sqrt (mul_nonneg ha.le hr)]
  norm_num [mul_re]
  ring

/-- The literal exterior Cauchy jump factor in the physical gauge. -/
def kapaevPhysicalExteriorJump (a ε r : ℝ) (σ : ℂ) (D : Mat2) : Mat2 :=
  let u := kapaevExteriorDisplacement a ε r
  Complex.exp (-2 * kapaevG a (kapaevAiryScaledLeftRay a ε r)) •
    (kapaevSaddleOuterGauge a σ u * D * kapaevSaddleOuterGaugeInv a σ u)

/-- The residual jump after one literal exterior half-phase has been split off. -/
def kapaevPhysicalExteriorHalfJump (a ε r : ℝ) (σ : ℂ) (D : Mat2) : Mat2 :=
  let u := kapaevExteriorDisplacement a ε r
  kapaevExteriorHalfPhase a ε r •
    (kapaevSaddleOuterGauge a σ u * D * kapaevSaddleOuterGaugeInv a σ u)

/-- Restoring the same exterior half-phase gives the exact original physical jump. -/
theorem kapaevPhysicalExteriorHalfJump_restore (a ε r : ℝ) (σ : ℂ) (D : Mat2) :
    kapaevExteriorHalfPhase a ε r • kapaevPhysicalExteriorHalfJump a ε r σ D =
      kapaevPhysicalExteriorJump a ε r σ D := by
  rw [kapaevPhysicalExteriorHalfJump, kapaevPhysicalExteriorJump, smul_smul, ← pow_two,
    kapaevExteriorHalfPhase_sq]

private lemma sqrt_mul_exterior_exp_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hb₁ : b ≤ 1) :
    Real.sqrt x * Real.exp (-(2 * b) * x) ≤ b⁻¹ * Real.exp (-b * x) := by
  have hx₀ : Real.sqrt x ≤ 1 + x := by
    nlinarith only [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1 / 2)]
  have hScale : Real.sqrt x * b ≤ b * (1 + x) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hx₀ hb.le
  have hE : Real.sqrt x * b ≤ Real.exp (b * x) :=
    (by linarith only [hScale, hb₁] : Real.sqrt x * b ≤ b * x + 1).trans (Real.add_one_le_exp _)
  have hS := (le_div_iff₀ hb).mpr hE
  rw [div_eq_mul_inv, mul_comm (Real.exp (b * x))] at hS
  calc
    _ ≤ (b⁻¹ * Real.exp (b * x)) * Real.exp (-(2 * b) * x) :=
      mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 680000 in
-- The original physical gauges use the matrix and scalar norms on the same spectral point.
private theorem exists_norm_kapaevExteriorConjugate_le (σ : ℂ) (D : Mat2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a ε r : ℝ}, 1 ≤ a → ε ^ 2 = 1 → 0 ≤ r → 1 ≤ a * r →
      let u := kapaevExteriorDisplacement a ε r
      ‖kapaevSaddleOuterGauge a σ u * D * kapaevSaddleOuterGaugeInv a σ u‖ ≤ B * Real.sqrt (a * r) := by
  obtain ⟨B, hB, hGauge⟩ := exists_norm_kapaevSaddleOuterGauge_pair_leftHalfPlane_le σ
  refine ⟨4 * B ^ 2 * ‖D‖, by positivity, ?_⟩
  intro a ε r ha hε hr hR
  have hA : 0 < a := by linarith only [ha]
  let x := a * r
  have hx : 0 < x := zero_lt_one.trans_le hR
  let u := kapaevExteriorDisplacement a ε r
  have hU : ‖u‖ = x := norm_kapaevExteriorDisplacement hA hε hr
  have hHalf : u.re ≤ a := by
    rw [show u.re = -(a * r) / 2 from re_kapaevExteriorDisplacement hA hε hr]
    linarith only [hx, hA]
  have hp := hGauge ha (by rw [hU]; exact hR) hHalf
  rw [hU] at hp
  let P := kapaevSaddleOuterGauge a σ u
  let Q := kapaevSaddleOuterGaugeInv a σ u
  have hPow : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  change ‖P * D * Q‖ ≤ (4 * B ^ 2 * ‖D‖) * Real.sqrt x
  calc
    _ ≤ 2 * ‖P * D‖ * ‖Q‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * (B * x ^ (1 / 4 : ℝ)) * ‖D‖) * (B * x ^ (1 / 4 : ℝ)) := by
      have hP := (mat2_norm_mul_le P D).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1 (by norm_num)) (norm_nonneg D))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hp.2
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [← hPow]; ring

/-- The original exterior jump keeps uniform exponential decay after conjugation by both gauges. -/
theorem exists_norm_kapaevPhysicalExteriorJump_le (σ : ℂ) (D : Mat2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a ε r : ℝ}, 1 ≤ a → ε ^ 2 = 1 → 0 ≤ r → 1 ≤ a * r →
      ‖kapaevPhysicalExteriorJump a ε r σ D‖ ≤
        C * Real.exp (-8 * a) * Real.exp (-(2 / 5 : ℝ) * (a * r)) := by
  obtain ⟨B, hB, hConj⟩ := exists_norm_kapaevExteriorConjugate_le σ D
  refine ⟨B * (5 / 2), by positivity, ?_⟩
  intro a ε r ha hε hr hR
  have hA : 0 < a := by linarith only [ha]
  have hx : 0 ≤ a * r := mul_nonneg hA.le hr
  have hPhase : ‖Complex.exp (-2 * kapaevG a (kapaevAiryScaledLeftRay a ε r))‖ ≤
      Real.exp (-8 * a) * Real.exp (-(4 / 5 : ℝ) * (a * r)) := by
    rw [kapaevAiryScaledLeftRay_eq hA hr]
    have h := norm_kapaevAiryLeftRay_exponential_le hA.le hε (Real.one_le_sqrt.mpr hR)
    rw [Real.sq_sqrt hx] at h
    exact h
  rw [kapaevPhysicalExteriorJump, norm_smul]
  calc
    _ ≤ (Real.exp (-8 * a) * Real.exp (-(4 / 5 : ℝ) * (a * r))) * (B * Real.sqrt (a * r)) :=
      mul_le_mul hPhase (hConj ha hε hr hR) (norm_nonneg _) (by positivity)
    _ = (B * Real.exp (-8 * a)) * (Real.sqrt (a * r) * Real.exp (-(4 / 5 : ℝ) * (a * r))) := by ring
    _ ≤ (B * Real.exp (-8 * a)) * ((2 / 5 : ℝ)⁻¹ * Real.exp (-(2 / 5 : ℝ) * (a * r))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (sqrt_mul_exterior_exp_le hx (by norm_num : 0 < (2 / 5 : ℝ)) (by norm_num))
      norm_num
    _ = _ := by norm_num; ring

/-- The residual original exterior jump is still exponentially small after phase factorization. -/
theorem exists_norm_kapaevPhysicalExteriorHalfJump_le (σ : ℂ) (D : Mat2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a ε r : ℝ}, 1 ≤ a → ε ^ 2 = 1 → 0 ≤ r → 1 ≤ a * r →
      ‖kapaevPhysicalExteriorHalfJump a ε r σ D‖ ≤
        C * Real.exp (-4 * a) * Real.exp (-(1 / 5 : ℝ) * (a * r)) := by
  obtain ⟨B, hB, hConj⟩ := exists_norm_kapaevExteriorConjugate_le σ D
  refine ⟨B * 5, by positivity, ?_⟩
  intro a ε r ha hε hr hR
  have hA : 0 < a := by linarith only [ha]
  have hx : 0 ≤ a * r := mul_nonneg hA.le hr
  rw [kapaevPhysicalExteriorHalfJump, norm_smul]
  calc
    _ ≤ (Real.exp (-4 * a) * Real.exp (-(2 / 5 : ℝ) * (a * r))) * (B * Real.sqrt (a * r)) :=
      mul_le_mul (norm_kapaevExteriorHalfPhase_le hA hε hr hR) (hConj ha hε hr hR)
        (norm_nonneg _) (by positivity)
    _ = (B * Real.exp (-4 * a)) * (Real.sqrt (a * r) * Real.exp (-(2 / 5 : ℝ) * (a * r))) := by ring
    _ ≤ (B * Real.exp (-4 * a)) * ((1 / 5 : ℝ)⁻¹ * Real.exp (-(1 / 5 : ℝ) * (a * r))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (sqrt_mul_exterior_exp_le hx (by norm_num : 0 < (1 / 5 : ℝ)) (by norm_num))
      norm_num
    _ = _ := by norm_num; ring

end WP.Analysis.PainleveKapaevSaddleActual
