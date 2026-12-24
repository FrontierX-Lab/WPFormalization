import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevRotation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryFrameSectorMatching
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInfinityBranchGauge

/-! The actual principal branch gauge and phase under the spectral rotations.
The argument condition keeps both points on the branch of the already constructed gauge. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Set Matrix
open PainleveInfinityActual ActualAiry

def kapaevSpectralAngle (k : ℤ) : ℝ := 2 * Real.pi * k / 5

def kapaevQuarterRotation (k : ℤ) : ℂ :=
  exp (((kapaevSpectralAngle k : ℝ) : ℂ) * I / 4)

def kapaevPhaseSign (k : ℤ) : ℂ :=
  exp ((k : ℂ) * (Real.pi : ℂ) * I)

lemma kapaevRotation_sq (k : ℤ) :
    kapaevRotation k ^ 2 = exp ((kapaevSpectralAngle k : ℂ) * I) := by
  rw [kapaevRotation, ← exp_nat_mul]
  change exp ((2 : ℂ) * _) = _
  have h : (2 : ℂ) * (-I * ((4 * Real.pi * k / 5 : ℝ) : ℂ)) =
      (kapaevSpectralAngle k : ℂ) * I + (-k : ℤ) * (2 * (Real.pi : ℂ) * I) := by
    simp only [kapaevSpectralAngle]
    push_cast
    ring
  rw [h, exp_add, exp_int_mul]
  rw [show (2 : ℂ) * (Real.pi : ℂ) * I =
      (Real.pi : ℂ) * I + (Real.pi : ℂ) * I by ring, exp_add, exp_pi_mul_I]
  norm_num

lemma kapaevQuarterRotation_ne_zero (k : ℤ) : kapaevQuarterRotation k ≠ 0 :=
  exp_ne_zero _

lemma kapaevQuarterRotation_sq (k : ℤ) :
    kapaevQuarterRotation k ^ 2 = kapaevPhaseSign k * kapaevRotation k := by
  rw [kapaevQuarterRotation, kapaevPhaseSign, kapaevRotation, ← exp_nat_mul, ← exp_add]
  congr 1
  unfold kapaevSpectralAngle
  push_cast
  ring

lemma kapaevQuarterRotation_ten (k : ℤ) :
    kapaevQuarterRotation k ^ 10 = kapaevPhaseSign k := by
  rw [kapaevQuarterRotation, kapaevPhaseSign, ← exp_nat_mul]
  congr 1
  unfold kapaevSpectralAngle
  push_cast
  ring

lemma kapaevPhaseSign_eq (k : ℤ) : kapaevPhaseSign k = (-1 : ℂ) ^ k := by
  rw [kapaevPhaseSign, mul_assoc, exp_int_mul, exp_pi_mul_I]

lemma kapaevSpectralAngle_mem (k : ℤ) (hl : -2 ≤ k) (hu : k ≤ 2) :
    kapaevSpectralAngle k ∈ Ioc (-Real.pi) Real.pi := by
  have hl' : (-2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hl
  have hu' : (k : ℝ) ≤ 2 := by exact_mod_cast hu
  have hp : 0 ≤ 2 * Real.pi := by positivity
  have hb₁ := mul_le_mul_of_nonneg_left hl' hp
  have hb₂ := mul_le_mul_of_nonneg_left hu' hp
  constructor
  · change -Real.pi < 2 * Real.pi * (k : ℝ) / 5
    linarith [Real.pi_pos]
  · change 2 * Real.pi * (k : ℝ) / 5 ≤ Real.pi
    linarith [Real.pi_pos]

lemma branchQuarter_kapaevRotation (k : ℤ) {z : ℂ} (hz : z ≠ 0)
    (hk : kapaevSpectralAngle k ∈ Ioc (-Real.pi) Real.pi)
    (ha : kapaevSpectralAngle k + arg z ∈ Ioc (-Real.pi) Real.pi) :
    branchQuarter (kapaevRotation k ^ 2 * z) = kapaevQuarterRotation k * branchQuarter z := by
  unfold branchQuarter kapaevQuarterRotation
  rw [kapaevRotation_sq, airyRotation_cpow _ hz hk ha]
  congr 2
  ring

/-- The same branch phase is preserved with the sign that exchanges the
growing and recessive columns on odd spectral rotations. -/
theorem infinityTheta_kapaevRotation (k : ℤ) (x : ℂ) {z : ℂ} (hz : z ≠ 0)
    (hk : kapaevSpectralAngle k ∈ Ioc (-Real.pi) Real.pi)
    (ha : kapaevSpectralAngle k + arg z ∈ Ioc (-Real.pi) Real.pi) :
    infinityTheta x (kapaevRotation k ^ 2 * z) =
      kapaevPhaseSign k * infinityTheta (kapaevRotation k * x) z := by
  have hroot : branchRoot (kapaevRotation k ^ 2 * z) =
      kapaevQuarterRotation k ^ 2 * branchRoot z := by
    rw [← branchQuarter_sq, branchQuarter_kapaevRotation k hz hk ha, mul_pow, branchQuarter_sq]
  rw [infinityTheta_root_form, infinityTheta_root_form, hroot, mul_pow, ← pow_mul]
  have hpow : (2 : ℕ) * 5 = 10 := rfl
  rw [hpow, kapaevQuarterRotation_ten, kapaevQuarterRotation_sq]
  ring

/-- The change of the same two infinity eigenvectors at the branch-safe rotation. -/
def kapaevEigenvectorRotation (k : ℤ) : Mat2 :=
  infinityUnit * !![1, 0; 0, kapaevPhaseSign k] * infinityUnit

/-- Exact covariance of the original diagonal branch gauge. -/
theorem branchGauge_kapaevRotation (k : ℤ) {z : ℂ} (hz : z ≠ 0)
    (hk : kapaevSpectralAngle k ∈ Ioc (-Real.pi) Real.pi)
    (ha : kapaevSpectralAngle k + arg z ∈ Ioc (-Real.pi) Real.pi) :
    kapaevRotationFrame k * branchGauge z =
      (kapaevRotation k / kapaevQuarterRotation k) •
        (branchGauge (kapaevRotation k ^ 2 * z) * kapaevEigenvectorRotation k) := by
  have hq := kapaevQuarterRotation_ne_zero k
  have hzq := branchQuarter_ne_zero hz
  have hs := kapaevQuarterRotation_sq k
  unfold branchGauge kapaevEigenvectorRotation
  have hgroup (Q S : Mat2) :
      (Q * infinityUnit) * (infinityUnit * S * infinityUnit) = Q * S * infinityUnit := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc Q infinityUnit infinityUnit,
      infinityUnit_mul_self, mul_one]
  rw [branchQuarter_kapaevRotation k hz hk ha, hgroup, ← smul_mul_assoc, ← mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kapaevRotationFrame, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  simpa only [mul_comm (kapaevRotation k) (kapaevPhaseSign k)] using hs
end WP.Analysis.PainleveKapaevActual
