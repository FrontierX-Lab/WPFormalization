module
public import Papers.WP.Proof.Analysis.Cohomology.DiskAlternatingArea
import Mathlib.Tactic.Linarith

/-! Determinant and physical norm of the radial and angular derivatives of a
two-dimensional normal chart. -/

public section
noncomputable section
set_option autoImplicit false
open Complex

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

private theorem orientedArea_radial_angular (v : ℂ) (b : ℝ) :
    Complex.basisOneI.det ![v, (b : ℂ) * I * v] = b * ‖v‖ ^ 2 := by
  rw [DiskAlternatingArea.basisOneI_det, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- The actual determinant is the ratio of radial and angular area forms,
with the initial and terminal conformal weights. -/
theorem weighted_normalFrame_det {L : ℂ →L[ℝ] ℂ} {v V : ℂ} {b m n : ℝ}
    (hv : v ≠ 0) (hV : L v = V) (hJ : L (I * v) = (b : ℂ) * I * V)
    (hSpeed : n * ‖V‖ ^ 2 = m * ‖v‖ ^ 2) :
    n * LinearMap.det L.toLinearMap = m * b := by
  have h := Complex.basisOneI.det_comp L.toLinearMap ![v, I * v]
  have hL : (L.toLinearMap ∘ ![v, I * v]) = ![V, (b : ℂ) * I * V] := by
    funext k
    fin_cases k
    · exact hV
    · exact hJ
  rw [hL, orientedArea_radial_angular] at h
  have hArea : Complex.basisOneI.det ![v, I * v] = ‖v‖ ^ 2 := by
    simpa only [one_mul, Complex.ofReal_one] using orientedArea_radial_angular v 1
  rw [hArea] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  calc
    n * LinearMap.det L.toLinearMap * ‖v‖ ^ 2 =
        n * (LinearMap.det L.toLinearMap * ‖v‖ ^ 2) := by ring
    _ = n * (b * ‖V‖ ^ 2) := congrArg (n * ·) h.symm
    _ = b * (n * ‖V‖ ^ 2) := by ring
    _ = m * b * ‖v‖ ^ 2 := by rw [hSpeed]; ring

private theorem complex_coordinate_decomposition (u v : ℂ) (hv : v ≠ 0) :
    u = (u / v).re • v + (u / v).im • (I * v) := by
  let q := u / v
  have h := Complex.re_add_im q
  have hu : q * v = u := div_mul_cancel₀ u hv
  calc
    u = q * v := hu.symm
    _ = ((q.re : ℂ) + (q.im : ℂ) * I) * v := congrArg (· * v) h.symm
    _ = q.re • v + q.im • (I * v) := by
      simp only [Complex.real_smul]
      ring

private theorem normalFrame_weighted_norm_sq {L : ℂ →L[ℝ] ℂ} {v V : ℂ} {b m n : ℝ}
    (hv : v ≠ 0) (hV : L v = V) (hJ : L (I * v) = (b : ℂ) * I * V)
    (hSpeed : n * ‖V‖ ^ 2 = m * ‖v‖ ^ 2) (u : ℂ) :
    n * ‖L u‖ ^ 2 =
      (m * ‖v‖ ^ 2) * ((u / v).re ^ 2 + b ^ 2 * (u / v).im ^ 2) := by
  let q := u / v
  have hU : L u = ((q.re : ℂ) + (q.im * b : ℝ) * I) * V := by
    rw [complex_coordinate_decomposition u v hv, map_add, map_smul, map_smul, hV, hJ]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [hU, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_im, Complex.I_re,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  rw [mul_left_comm n, hSpeed]
  ring

/-- The Jacobi coefficient bound supplies both bounds on the physical
differential and the exact physical density of the normal chart. -/
theorem normalFrame_area_and_energy_comparison
    {L : ℂ →L[ℝ] ℂ} {v V : ℂ} {b m n : ℝ}
    (hv : v ≠ 0) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hV : L v = V) (hJ : L (I * v) = (b : ℂ) * I * V)
    (hSpeed : n * ‖V‖ ^ 2 = m * ‖v‖ ^ 2)
    (hb₁ : 1 / 2 ≤ b) (hb₂ : b ≤ 3 / 2) :
    n * |LinearMap.det L.toLinearMap| = m * b ∧
      ∀ u : ℂ, m / 4 * ‖u‖ ^ 2 ≤ n * ‖L u‖ ^ 2 ∧
      n * ‖L u‖ ^ 2 ≤ 9 / 4 * m * ‖u‖ ^ 2 := by
  refine ⟨?_, fun u ↦ ?_⟩
  · have hD := weighted_normalFrame_det hv hV hJ hSpeed
    have hb : 0 ≤ b := by linarith
    simpa only [abs_mul, abs_of_nonneg hn, abs_of_nonneg hm, abs_of_nonneg hb] using
      congrArg abs hD
  · let q := u / v
    let m₀ := m * ‖v‖ ^ 2
    have hm₀ : 0 ≤ m₀ := by dsimp [m₀]; positivity
    have hNorm : m * ‖u‖ ^ 2 = m₀ * (q.re ^ 2 + q.im ^ 2) := by
      have hQ : q * v = u := div_mul_cancel₀ _ hv
      have hNormQ : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      calc
        m * ‖u‖ ^ 2 = m * ‖q * v‖ ^ 2 := by rw [hQ]
        _ = m₀ * ‖q‖ ^ 2 := by rw [norm_mul, mul_pow]; dsimp [m₀]; ring
        _ = m₀ * (q.re ^ 2 + q.im ^ 2) := by rw [hNormQ]
    have hB₁ : (1 / 2 : ℝ) ^ 2 ≤ b ^ 2 :=
      (sq_le_sq₀ (by norm_num) (by linarith)).mpr hb₁
    have hB₂ : b ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by norm_num)).mpr hb₂
    have hLo : (q.re ^ 2 + q.im ^ 2) / 4 ≤ q.re ^ 2 + b ^ 2 * q.im ^ 2 := by
      nlinarith only [sq_nonneg q.re, mul_le_mul_of_nonneg_right hB₁ (sq_nonneg q.im)]
    have hHi : q.re ^ 2 + b ^ 2 * q.im ^ 2 ≤ 9 / 4 * (q.re ^ 2 + q.im ^ 2) := by
      nlinarith only [sq_nonneg q.re, mul_le_mul_of_nonneg_right hB₂ (sq_nonneg q.im)]
    rw [normalFrame_weighted_norm_sq hv hV hJ hSpeed]
    have hL := mul_le_mul_of_nonneg_left hLo hm₀
    have hU := mul_le_mul_of_nonneg_left hHi hm₀
    constructor
    · calc
        m / 4 * ‖u‖ ^ 2 = (m * ‖u‖ ^ 2) / 4 := by ring
        _ = m₀ * ((q.re ^ 2 + q.im ^ 2) / 4) := by rw [hNorm]; ring
        _ ≤ m₀ * (q.re ^ 2 + b ^ 2 * q.im ^ 2) := hL
    · calc
        m₀ * (q.re ^ 2 + b ^ 2 * q.im ^ 2) ≤ m₀ * (9 / 4 * (q.re ^ 2 + q.im ^ 2)) := hU
        _ = 9 / 4 * (m * ‖u‖ ^ 2) := by rw [hNorm]; ring
        _ = 9 / 4 * m * ‖u‖ ^ 2 := by ring

end WP.V5.Geometry.ConformalNormal.MetricConstruction
