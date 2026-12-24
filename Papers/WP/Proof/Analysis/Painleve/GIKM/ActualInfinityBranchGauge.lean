import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralParameterCompatibility
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Printed Kapaev infinity gauge on ONE actual principal slit branch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveInfinityActual
open Complex Set Filter Metric Matrix
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise

def sigma3 : Mat2 := !![1, 0; 0, -1]
def sigma1 : Mat2 := !![0, 1; 1, 0]
def sigmaJ : Mat2 := !![0, 1; -1, 0]
def infinityUnit : Mat2 := (Real.sqrt 2 : ℂ)⁻¹ • !![1, 1; 1, -1]
def branchQuarter (lam : ℂ) : ℂ := lam ^ (1 / 4 : ℂ)
def branchRoot (lam : ℂ) : ℂ := lam ^ (1 / 2 : ℂ)
def infinityTheta (x lam : ℂ) : ℂ := (4 / 5 : ℂ) * lam ^ (5 / 2 : ℂ) + x * branchRoot lam

def branchGauge (lam : ℂ) : Mat2 :=
  !![branchQuarter lam, 0; 0, (branchQuarter lam)⁻¹] * infinityUnit

def branchGaugeInv (lam : ℂ) : Mat2 :=
  infinityUnit * !![(branchQuarter lam)⁻¹, 0; 0, branchQuarter lam]

lemma sqrtTwo_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

lemma sqrtTwo_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)

lemma infinityUnit_mul_self : infinityUnit * infinityUnit = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [infinityUnit, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [sqrtTwo_ne_zero]
  all_goals ring_nf
  all_goals simp only [sqrtTwo_sq]

lemma infinityUnit_det : Matrix.det infinityUnit = -1 := by
  simp [infinityUnit, Matrix.det_fin_two]
  field_simp [sqrtTwo_ne_zero]
  ring_nf
  simp only [sqrtTwo_sq]

lemma branchRoot_sq (lam : ℂ) : branchRoot lam ^ 2 = lam := by
  rw [branchRoot, ← Complex.cpow_mul_nat]
  norm_num

lemma branchQuarter_sq (lam : ℂ) : branchQuarter lam ^ 2 = branchRoot lam := by
  rw [branchQuarter, branchRoot, ← Complex.cpow_mul_nat]
  norm_num

lemma branchRoot_ne_zero {lam : ℂ} (hlam : lam ≠ 0) : branchRoot lam ≠ 0 := by
  intro h
  have := branchRoot_sq lam
  simp only [h, zero_pow (by decide : 2 ≠ 0)] at this
  exact hlam this.symm

lemma branchQuarter_ne_zero {lam : ℂ} (hlam : lam ≠ 0) : branchQuarter lam ≠ 0 := by
  intro h
  have := branchQuarter_sq lam
  simp only [h, zero_pow (by decide : 2 ≠ 0)] at this
  exact branchRoot_ne_zero hlam this.symm

lemma branchRoot_hasDerivAt {lam : ℂ} (hlam : lam ∈ slitPlane) :
    HasDerivAt branchRoot (1 / (2 * branchRoot lam)) lam := by
  have h0 := slitPlane_ne_zero hlam
  have ht := branchRoot_ne_zero h0
  apply (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hlam).hasDerivAt.congr_deriv
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  change (1 / 2 : ℂ) * (branchRoot lam / lam) = _
  field_simp
  linear_combination branchRoot_sq lam

lemma branchQuarter_hasDerivAt {lam : ℂ} (hlam : lam ∈ slitPlane) :
    HasDerivAt branchQuarter (branchQuarter lam / (4 * lam)) lam := by
  have h0 := slitPlane_ne_zero hlam
  apply (Complex.hasStrictDerivAt_cpow_const (c := (1 / 4 : ℂ)) hlam).hasDerivAt.congr_deriv
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  change (1 / 4 : ℂ) * (branchQuarter lam / lam) = _
  ring

lemma infinityTheta_root_form (x lam : ℂ) :
    infinityTheta x lam = (4 / 5 : ℂ) * branchRoot lam ^ 5 + x * branchRoot lam := by
  have he : lam ^ (5 / 2 : ℂ) = branchRoot lam ^ 5 := by
    rw [branchRoot, ← Complex.cpow_mul_nat]
    norm_num
  rw [infinityTheta, he]

lemma infinityTheta_hasDerivAt (x : ℂ) {lam : ℂ} (hlam : lam ∈ slitPlane) :
    HasDerivAt (infinityTheta x) (2 * branchRoot lam ^ 3 + x / (2 * branchRoot lam)) lam := by
  have he : infinityTheta x = fun z => (4 / 5 : ℂ) * branchRoot z ^ 5 + x * branchRoot z :=
    funext (infinityTheta_root_form x)
  rw [he]
  apply (((branchRoot_hasDerivAt hlam).pow 5).const_mul (4 / 5 : ℂ) |>.add
    ((branchRoot_hasDerivAt hlam).const_mul x)).congr_deriv
  field_simp
  ring

lemma branchGauge_inverse {lam : ℂ} (hlam : lam ≠ 0) :
    branchGaugeInv lam * branchGauge lam = 1 ∧ branchGauge lam * branchGaugeInv lam = 1 := by
  have hq := branchQuarter_ne_zero hlam
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [branchGaugeInv, branchGauge, infinityUnit, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [sqrtTwo_ne_zero]
  all_goals ring_nf
  all_goals simp only [sqrtTwo_sq]

lemma branchGauge_det {lam : ℂ} (hlam : lam ≠ 0) : Matrix.det (branchGauge lam) = -1 := by
  rw [branchGauge, Matrix.det_mul, infinityUnit_det]
  simp [Matrix.det_fin_two, branchQuarter_ne_zero hlam]

lemma branchGauge_hasDerivAt {lam : ℂ} (hlam : lam ∈ slitPlane) :
    HasDerivAt branchGauge
      (!![branchQuarter lam / (4 * lam), 0;
        0, -(branchQuarter lam / (4 * lam)) / branchQuarter lam ^ 2] * infinityUnit) lam := by
  have hd : HasDerivAt (fun z => !![branchQuarter z, 0; 0, (branchQuarter z)⁻¹])
      !![branchQuarter lam / (4 * lam), 0;
        0, -(branchQuarter lam / (4 * lam)) / branchQuarter lam ^ 2] lam := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact branchQuarter_hasDerivAt hlam
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact (branchQuarter_hasDerivAt hlam).inv
        (branchQuarter_ne_zero (slitPlane_ne_zero hlam))
  convert! mat2_hasDerivAt_mul hd (hasDerivAt_const lam infinityUnit) using 1
  simp only [mul_zero, add_zero]

/-- Exact actual transformed coefficient, not an asymptotic or a caller-supplied residual. -/
def branchCoefficient (k : ℤ) (x lam : ℂ) : Mat2 :=
  let t := branchRoot lam
  let y := actualKapaevY k x
  let z := deriv (actualKapaevY k) x
  !![2 * t ^ 3 + (x + 2 * y ^ 2) / (2 * t),
      -z - 2 * y * t - (x + 2 * y ^ 2) / (2 * t) - 1 / (4 * t ^ 2);
    -z + 2 * y * t + (x + 2 * y ^ 2) / (2 * t) - 1 / (4 * t ^ 2),
      -(2 * t ^ 3 + (x + 2 * y ^ 2) / (2 * t))]

/-- The printed branch gauge gives this EXACT same-A coefficient on the slit plane. -/
theorem actual_branch_gauge_coefficient (k : ℤ) (x : ℂ) {lam : ℂ}
    (hlam : lam ∈ slitPlane) :
    branchGaugeInv lam * actualLaxA k lam x * branchGauge lam -
      branchGaugeInv lam * deriv branchGauge lam = branchCoefficient k x lam := by
  rw [(branchGauge_hasDerivAt hlam).deriv]
  have hq := branchQuarter_ne_zero (slitPlane_ne_zero hlam)
  have ht := branchQuarter_sq lam
  have hl : branchQuarter lam ^ 4 = lam := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, branchQuarter_sq, branchRoot_sq]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    dsimp only [branchGaugeInv, branchGauge, branchCoefficient, infinityUnit, actualLaxA]
    generalize hQ : branchQuarter lam = q at *
    rw [← ht, ← hl]
    simp
    field_simp [hq, sqrtTwo_ne_zero]
    ring_nf
    simp only [sqrtTwo_sq]
    ring

end WP.Analysis.PainleveInfinityActual
