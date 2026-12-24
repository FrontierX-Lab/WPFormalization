import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModeRelativeGauge
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevShiftedSpectralMatching
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevGaugeScaledError

/-! The inverse of the exact modes preserves the original spectral normalization at infinity. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

/-- The exact upper triangular inverse in the original spectral gauge. -/
def saddleExactModeRelativeGaugeInv (k : ℤ) (a : ℝ) (z : ℂ) : Mat2 :=
  let p := saddleExactModeRelativeScale k a z
  let s := saddleExactModeRelativeShear k a z
  !![p⁻¹, -p⁻¹ * s; 0, 1]

/-- The inverse of the actual shifted spectral eigencolumns. -/
def actualSaddleSpectralModeFrameInv (k : ℤ) (a : ℝ) (z : ℂ) : Mat2 :=
  branchGaugeInv (z + 2 * (a : ℂ)) * saddleExactModeRelativeGaugeInv k a z

lemma saddleExactModeRelativeGauge_inverse {k : ℤ} {a : ℝ} {z : ℂ}
    (hp : saddleExactModeRelativeScale k a z ≠ 0) :
    saddleExactModeRelativeGaugeInv k a z * saddleExactModeRelativeGauge k a z = 1 ∧
      saddleExactModeRelativeGauge k a z * saddleExactModeRelativeGaugeInv k a z = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [saddleExactModeRelativeGaugeInv, saddleExactModeRelativeGauge, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two, hp] <;> field_simp [hp]

/-- Both inverse laws use the actual exact mode frame and the nonzero branch. -/
theorem actualSaddleSpectralModeFrame_inverse {k : ℤ} {a : ℝ} {z : ℂ}
    (hz : z + 2 * a ≠ 0) (hy : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0)
    (hp : saddleExactModeRelativeScale k a z ≠ 0) :
    actualSaddleSpectralModeFrameInv k a z * actualSaddleSpectralModeFrame k a z = 1 ∧
      actualSaddleSpectralModeFrame k a z * actualSaddleSpectralModeFrameInv k a z = 1 := by
  rw [actualSaddleSpectralModeFrame_factor k a hz hy]
  unfold actualSaddleSpectralModeFrameInv
  constructor
  · rw [mul_assoc, ← mul_assoc (saddleExactModeRelativeGaugeInv k a z),
      (saddleExactModeRelativeGauge_inverse hp).1, one_mul, (branchGauge_inverse hz).1]
  · rw [mul_assoc, ← mul_assoc (branchGauge _), (branchGauge_inverse hz).2, one_mul,
      (saddleExactModeRelativeGauge_inverse hp).2]

private lemma tendsto_inv_of_norm_atTop {Z : ℝ → ℂ} (hZ : Tendsto (fun t => ‖Z t‖) atTop atTop) :
    Tendsto (fun t => (Z t)⁻¹) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [norm_inv]
  change Tendsto ((fun t : ℝ => t⁻¹) ∘ fun t => ‖Z t‖) atTop (𝓝 0)
  exact tendsto_inv_atTop_zero.comp hZ

private lemma norm_sub_const_tendsto_atTop {Z : ℝ → ℂ} (hZ : Tendsto (fun t => ‖Z t‖) atTop atTop)
    (c : ℂ) : Tendsto (fun t => ‖Z t - c‖) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [hZ.eventually_ge_atTop (m + ‖c‖)] with t ht
  linarith only [ht, norm_sub_norm_le (Z t) c]

/-- The exact relative scale tends to one wherever the original spectral modulus diverges. -/
theorem tendsto_saddleExactModeRelativeScale_of_norm_atTop (k : ℤ) (a : ℝ) {Z : ℝ → ℂ}
    (hZ : Tendsto (fun t => ‖Z t‖) atTop atTop) :
    Tendsto (fun t => saddleExactModeRelativeScale k a (Z t)) atTop (𝓝 1) := by
  let y := actualKapaevY k (-6 * (a : ℂ) ^ 2)
  have hI := tendsto_inv_of_norm_atTop (norm_sub_const_tendsto_atTop hZ y)
  have hQuot : Tendsto (fun t => (Z t - a) / (Z t - y)) atTop (𝓝 1) := by
    have h := (hI.const_mul (y - (a : ℂ))).const_add (1 : ℂ)
    rw [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [(norm_sub_const_tendsto_atTop hZ y).eventually_gt_atTop 0] with t ht
    have hN := norm_pos_iff.mp ht
    rw [← div_eq_mul_inv]
    field_simp [hN]
    ring
  have hShift : Tendsto (fun t => ‖Z t + 2 * (a : ℂ)‖) atTop atTop := by
    simpa only [sub_neg_eq_add] using norm_sub_const_tendsto_atTop hZ (-(2 * (a : ℂ)))
  have hDinv : Tendsto (fun t => (saddleSpectralModelEigenvalue a (Z t))⁻¹) atTop (𝓝 0) := by
    have hA := tendsto_inv_of_norm_atTop (norm_sub_const_tendsto_atTop hZ (a : ℂ))
    have hB := tendsto_branchRoot_inverse_of_tendsto_norm hShift
    have hRaw := (hB.mul hA).mul_const (2 : ℂ)⁻¹
    rw [mul_zero, zero_mul] at hRaw
    apply hRaw.congr
    intro t
    rw [saddleSpectralModelEigenvalue, _root_.mul_inv_rev, _root_.mul_inv_rev]
    ring
  have hS : Tendsto (fun t => 1 + saddleSpectralDiscriminantError k a /
      (saddleSpectralModelEigenvalue a (Z t)) ^ 2) atTop (𝓝 (1 : ℂ)) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      ((hDinv.pow 2).const_mul (saddleSpectralDiscriminantError k a)).const_add (1 : ℂ)
  have hOne : branchRoot 1 = 1 := by simp [branchRoot]
  have hRoot := (branchRoot_hasDerivAt (show (1 : ℂ) ∈ slitPlane by simp)).continuousAt.tendsto
  rw [hOne] at hRoot
  simpa only [saddleExactModeRelativeScale, y, Function.comp_def, mul_one] using hQuot.mul (hRoot.comp hS)

/-- The original scalar shear of the inverse gauge vanishes along the same spectral tails. -/
theorem tendsto_saddleExactModeRelativeShear_of_norm_atTop (k : ℤ) (a : ℝ) {Z : ℝ → ℂ}
    (hZ : Tendsto (fun t => ‖Z t‖) atTop atTop) :
    Tendsto (fun t => saddleExactModeRelativeShear k a (Z t)) atTop (𝓝 0) := by
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let v := deriv (actualKapaevY k) x
  have hI := tendsto_inv_of_norm_atTop (norm_sub_const_tendsto_atTop hZ y)
  simpa only [saddleExactModeRelativeShear, div_eq_mul_inv, _root_.mul_inv_rev, x, y, v,
    mul_assoc, mul_zero, zero_mul] using (hI.mul_const (2 : ℂ)⁻¹).const_mul (-v)

/-- Conjugating the inverse gauge by the original physical quarter root lowers the shear. -/
theorem branchGaugeInv_mul_exactModeRelativeInv_mul_branchGauge (k : ℤ) (a : ℝ) {z : ℂ}
    (hz : z + 2 * (a : ℂ) ≠ 0) :
    let w := z + 2 * (a : ℂ)
    let p := saddleExactModeRelativeScale k a z
    let s := saddleExactModeRelativeShear k a z
    branchGaugeInv w * saddleExactModeRelativeGaugeInv k a z * branchGauge w =
      infinityUnit * !![p⁻¹, (-p⁻¹ * s) / branchRoot w; 0, 1] * infinityUnit := by
  let w := z + 2 * (a : ℂ)
  let q := branchQuarter w
  have hq : q ≠ 0 := branchQuarter_ne_zero hz
  have hq2 : q ^ 2 = branchRoot w := branchQuarter_sq w
  have hq' : branchQuarter (z + (a : ℂ) * 2) ≠ 0 := by
    simpa only [mul_comm (a : ℂ) 2, q, w] using hq
  dsimp only
  rw [← hq2]
  unfold branchGauge branchGaugeInv saddleExactModeRelativeGaugeInv
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc _ _ infinityUnit, ← mul_assoc _ _ infinityUnit]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q, w, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [show branchQuarter w ≠ 0 from hq, hq'] <;> ring_nf <;>
    simp [mul_inv_cancel₀ hq']

end WP.Analysis.PainleveKapaevSaddleActual
