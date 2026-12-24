import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleContour
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDegenerateStokesProduct
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualVerticalGaugedMatrix
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleCoefficient
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleDensityTailBounds

/-! The variable physical saddle jump of the upper triangular Stokes factor. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveKapaevActual PainleveInfinityActual PainleveVerticalActual
open PainlevePhaseInverseActual
open scoped Matrix.Norms.Elementwise

private def upperStokesNilpotent : Mat2 := !![0, 1; 0, 0]

/-- The exact point-dependent physical saddle jump matrix in the shifted gauge. -/
def kapaevVariableSaddleMatrix (a q : ℝ) : Mat2 :=
  let s := branchRoot (saddleContour a q + 2 * (a : ℂ))
  !![1, -s; s⁻¹, -1]

private lemma branchGauge_upperStokesNilpotent {z : ℂ} (hz : z ≠ 0) :
    branchGauge z * upperStokesNilpotent * branchGaugeInv z =
      (1 / 2 : ℂ) • (!![1, -branchRoot z; (branchRoot z)⁻¹, -1] : Mat2) := by
  let p := branchQuarter z
  have hp : p ≠ 0 := branchQuarter_ne_zero hz
  have hp₂ : p ^ 2 = branchRoot z := branchQuarter_sq z
  rw [← hp₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [branchGauge, branchGaugeInv, upperStokesNilpotent, infinityUnit,
      Matrix.mul_apply, Fin.sum_univ_two, ← show p = branchQuarter z from rfl]
  all_goals field_simp [hp, sqrtTwo_ne_zero]
  all_goals ring_nf
  all_goals simp only [sqrtTwo_sq]

private lemma phaseDiagonal_upperStokes (s g : ℂ) :
    phaseDiagonal g * upperStokes s * phaseDiagonal (-g) =
      1 + (s * exp (2 * g)) • upperStokesNilpotent := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, upperStokes, upperStokesNilpotent, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.exp_neg, two_mul, Complex.exp_add, exp_ne_zero]
  ring

/-- The nilpotent upper Stokes matrix in the shifted spectral gauge. -/
def kapaevShiftedUpperMatrix (u : ℂ) : Mat2 :=
  let s := branchRoot u
  !![1, -s; s⁻¹, -1]

theorem kapaevShiftedUpperStokes_conjugation {u : ℂ} (hu : u ≠ 0) (G σ : ℂ) :
    (branchGauge u * phaseDiagonal G) * upperStokes σ *
        (phaseDiagonal (-G) * branchGaugeInv u) =
      1 + (σ / 2 * exp (2 * G)) • kapaevShiftedUpperMatrix u := by
  calc
    _ = branchGauge u * (phaseDiagonal G * upperStokes σ * phaseDiagonal (-G)) *
          branchGaugeInv u := by simp only [mul_assoc]
    _ = _ := by
      rw [phaseDiagonal_upperStokes, mul_add, add_mul, mul_one, (branchGauge_inverse hu).2,
        Matrix.mul_smul, Matrix.smul_mul, branchGauge_upperStokesNilpotent hu, smul_smul]
      have hc : σ * exp (2 * G) * (1 / 2) = σ / 2 * exp (2 * G) := by ring
      rw [hc]
      rfl

/-- On the entire physical saddle the original shifted spectral
conjugation gives the point-dependent nilpotent matrix. -/
theorem kapaevVariableSaddleJump_conjugation {a : ℝ} (ha : 0 < a) (q : ℝ) (σ : ℂ) :
    let z := saddleContour a q
    let w := z + 2 * (a : ℂ)
    let G := kapaevG a z
    (branchGauge w * phaseDiagonal G) * upperStokes σ *
        (phaseDiagonal (-G) * branchGaugeInv w) =
      1 + (σ / 2 * exp (2 * G)) • kapaevVariableSaddleMatrix a q := by
  intro z w G
  have hw : w ≠ 0 := slitPlane_ne_zero (saddleContour_shift_slit ha q)
  exact kapaevShiftedUpperStokes_conjugation hw G σ

/-- Restoring the shifted gauge converts the variable jump to the exact Stokes factor. -/
theorem kapaevVariableSaddleJump_mul_gauge {a : ℝ} (ha : 0 < a) (q : ℝ) (σ : ℂ) :
    let z := saddleContour a q
    let w := z + 2 * (a : ℂ)
    let G := kapaevG a z
    let P := branchGauge w * phaseDiagonal G
    (1 + (σ / 2 * exp (2 * G)) • kapaevVariableSaddleMatrix a q) * P = P * upperStokes σ := by
  intro z w G P
  have hw := slitPlane_ne_zero (saddleContour_shift_slit ha q)
  have hInv : (phaseDiagonal (-G) * branchGaugeInv w) * P = 1 := by
    dsimp only [P]
    calc
      _ = phaseDiagonal (-G) * (branchGaugeInv w * branchGauge w) * phaseDiagonal G := by
        simp only [mul_assoc]
      _ = _ := by rw [(branchGauge_inverse hw).1, mul_one, (phaseDiagonal_inverse G).2]
  rw [← kapaevVariableSaddleJump_conjugation ha q σ, mul_assoc (P * upperStokes σ), hInv, mul_one]

/-- The constant saddle model matrix is the exact central value of
the original point-dependent matrix. -/
theorem kapaevVariableSaddleMatrix_zero {a : ℝ} (ha : 0 < a) :
    kapaevVariableSaddleMatrix a 0 = saddleModelMatrix a := by
  have hRoot := saddleContour_root ha 0
  have hV : saddleV 0 = 1 := by norm_num [saddleV, saddleP, saddleD]
  rw [hV, mul_one] at hRoot
  unfold kapaevVariableSaddleMatrix saddleModelMatrix
  rw [hRoot]

theorem norm_kapaevVariableSaddleMatrix_sqrt_le {a : ℝ} (ha : 1 ≤ a) (q : ℝ) :
    ‖kapaevVariableSaddleMatrix a q‖ ≤ 3 * Real.sqrt (3 * a) * (1 + |q|) := by
  let r := branchRoot (saddleContour a q + 2 * (a : ℂ))
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hr : r = (Real.sqrt (3 * a) : ℂ) * saddleV q := saddleContour_root ha₀ q
  have hsqrt : 1 ≤ Real.sqrt (3 * a) := Real.one_le_sqrt.mpr (by linarith only [ha])
  have hVlow : 1 ≤ ‖saddleV q‖ := by
    have h := re_le_norm (saddleV q)
    have hRe : (saddleV q).re = saddleP q := by simp [saddleV, Complex.mul_re]
    rw [hRe] at h
    exact (saddleP_ge_one q).trans h
  have hrNorm : ‖r‖ = Real.sqrt (3 * a) * ‖saddleV q‖ := by
    rw [hr, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hrLow : 1 ≤ ‖r‖ := by rw [hrNorm]; exact one_le_mul_of_one_le_of_one_le hsqrt hVlow
  have hrInv : ‖r⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hrLow
  have hVUp : ‖saddleV q‖ ≤ 3 * (1 + |q|) := by
    unfold saddleV
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (saddleP_ge_one q)), norm_real, Real.norm_eq_abs]
    linarith only [saddleP_upper q]
  have hrUp : ‖r‖ ≤ 3 * Real.sqrt (3 * a) * (1 + |q|) := by
    rw [hrNorm]
    exact (mul_le_mul_of_nonneg_left hVUp (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hOne : 1 ≤ 3 * Real.sqrt (3 * a) * (1 + |q|) :=
    (by linarith only [hsqrt] : 1 ≤ 3 * Real.sqrt (3 * a)).trans (le_mul_of_one_le_right (by positivity)
      (by linarith only [abs_nonneg q]))
  change ‖(!![1, -r; r⁻¹, -1] : Mat2)‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  fin_cases i <;> fin_cases j
  · change ‖(1 : ℂ)‖ ≤ _
    simpa only [norm_one] using hOne
  · change ‖-r‖ ≤ _
    simpa only [norm_neg] using hrUp
  · exact hrInv.trans hOne
  · change ‖(-1 : ℂ)‖ ≤ _
    simpa only [norm_neg, norm_one] using hOne

theorem norm_kapaevVariableSaddleMatrix_le {a : ℝ} (ha : 1 ≤ a) (q : ℝ) :
    ‖kapaevVariableSaddleMatrix a q‖ ≤ 9 * a * (1 + |q|) := by
  have hsqrt : 1 ≤ Real.sqrt (3 * a) := Real.one_le_sqrt.mpr (by linarith only [ha])
  have hsqrtUp : Real.sqrt (3 * a) ≤ 3 * a := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 3 * a)
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hsqrt) (Real.sqrt_nonneg (3 * a))]
  exact (norm_kapaevVariableSaddleMatrix_sqrt_le ha q).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtUp (by norm_num))
      (by positivity : 0 ≤ 1 + |q|)).trans_eq (by ring))

end WP.Analysis.PainleveKapaevSaddleActual
