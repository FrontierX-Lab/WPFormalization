import Mathlib
/-! Quantitative planar estimates for three almost equidistant sites. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

def det (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem inner_eq (a b : ℂ) : ⟪a, b⟫_ℝ = a.re * b.re + a.im * b.im := by
  have h := norm_sub_sq_real a b
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
  linarith

theorem det_bound (a b : ℂ) : |det a b| ≤ ‖a‖ * ‖b‖ := by
  have e : det a b = ⟪Complex.I * a, b⟫_ℝ := by
    simp [det]
    ring
  rw [e]
  simpa using abs_real_inner_le_norm (Complex.I * a) b

theorem det_identity (p a b : ℂ) :
    a * b * conj (b - a) =
      ((‖p + b‖ ^ 2 - ‖p‖ ^ 2) • a - (‖p + a‖ ^ 2 - ‖p‖ ^ 2) • b) +
        (2 * det a b) • (Complex.I * p) := by
  apply Complex.ext <;> simp [det, Complex.sq_norm, Complex.normSq_apply] <;> ring

theorem separated_det {p a b : ℂ} (hp : ‖p‖ ≤ 20)
    (ha : 1 / 2 ≤ ‖a‖) (hb : 1 / 2 ≤ ‖b‖) (hc : 1 / 2 ≤ ‖b - a‖)
    (ha' : ‖a‖ ≤ 20) (hb' : ‖b‖ ≤ 20)
    (hu : |‖p + a‖ ^ 2 - ‖p‖ ^ 2| ≤ 1 / 1000)
    (hv : |‖p + b‖ ^ 2 - ‖p‖ ^ 2| ≤ 1 / 1000) :
    1 / 1000 ≤ |det a b| := by
  have h : 1 / 8 ≤ ‖a * b * conj (b - a)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc
      (1 : ℝ)/8 = (1 / 2)*(1 / 2)*(1 / 2) := by norm_num
      _ ≤ _ := by gcongr
  rw [det_identity p] at h
  have k := h.trans (norm_add_le _ _)
  have j := k.trans (add_le_add_left (norm_sub_le _ _) _)
  simp only [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at j
  have t : |‖p + b‖ ^ 2 - ‖p‖ ^ 2| * ‖a‖ + |‖p + a‖ ^ 2 - ‖p‖ ^ 2| * ‖b‖ +
      2 * |det a b| * ‖p‖ ≤ 1 / 1000 * 20 + 1 / 1000 * 20 + 2 * |det a b| * 20 := by
    gcongr
  linarith only [j, t]

theorem power_correction {a b : ℂ}
    (ha : ‖a‖ ≤ 20) (hb : ‖b‖ ≤ 20) (hd : 1 / 1000 ≤ |det a b|)
    {η u v : ℝ} (hu : |u| ≤ η) (hv : |v| ≤ η) :
    ∃ w : ℂ, 2 * ⟪w, a⟫_ℝ = u ∧ 2 * ⟪w, b⟫_ℝ = v ∧ ‖w‖ ≤ 20000 * η := by
  let w := (2 * det a b)⁻¹ • (v • (Complex.I * a) - u • (Complex.I * b))
  have hn : det a b ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hd)
  have he : 0 ≤ η := (abs_nonneg u).trans hu
  refine ⟨w, ?_, ?_, ?_⟩
  · have h : ⟪Complex.I * b, a⟫_ℝ = - det a b := by simp [det]
    have h' : ⟪Complex.I * a, a⟫_ℝ = 0 := by simp; ring
    unfold w
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, h, h']
    field_simp
    ring
  · have h : ⟪Complex.I * a, b⟫_ℝ = det a b := by simp [det]; ring
    have h' : ⟪Complex.I * b, b⟫_ℝ = 0 := by simp; ring
    unfold w
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, h, h']
    field_simp
    ring
  · unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
    calc
      _ ≤ (2 * (1 / 1000 : ℝ))⁻¹ * (η * 20 + η * 20) := by gcongr
      _ = _ := by ring

theorem inner_inverse {a b w : ℂ}
    (ha : ‖a‖ ≤ 20) (hb : ‖b‖ ≤ 20) (hd : 1 / 1000 ≤ |det a b|)
    {η : ℝ} (hu : |2 * ⟪w, a⟫_ℝ| ≤ η) (hv : |2 * ⟪w, b⟫_ℝ| ≤ η) :
    ‖w‖ ≤ 20000 * η := by
  obtain ⟨v, h1, h2, h3⟩ := power_correction ha hb hd hu hv
  have hn : det a b ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hd)
  rw [inner_eq, inner_eq] at h1 h2
  have he : w = v := by
    apply Complex.ext
    · apply mul_left_cancel₀ hn
      unfold det
      linear_combination -b.im / 2 * h1 + a.im / 2 * h2
    · apply mul_left_cancel₀ hn
      unfold det
      linear_combination b.re / 2 * h1 - a.re / 2 * h2
  exact he ▸ h3

end WP.V5.Spectral.PlanarCutoffs.Mesh
