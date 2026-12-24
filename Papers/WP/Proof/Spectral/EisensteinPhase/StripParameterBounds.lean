import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar bounds used in the middle-strip resolvent estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

theorem middle_strip_parameter_bounds (s : ℂ) (hs : 1 / 2 < s.re) (hs' : s.re ≤ 2)
    (hIm : 1 ≤ |s.im|) :
    let d := s.re - 1 / 2
    let q := 1 + ‖s‖
    let z := s * (1 - s)
    0 < d ∧ d ≤ 2 ∧ 1 ≤ q ∧ d ≤ |z.im| ∧ ‖z‖ ≤ q ^ 2 := by
  let d := s.re - 1 / 2
  let q := 1 + ‖s‖
  let z := s * (1 - s)
  have hd : 0 < d := sub_pos.mpr hs
  have hd2 : d ≤ 2 := by dsimp [d]; linarith only [hs']
  have hq : 1 ≤ q := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨hd, hd2, hq, ?_, ?_⟩
  · change d ≤ |z.im|
    have hzI : z.im = (1 - 2 * s.re) * s.im := by
      simp only [z, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
      ring
    rw [hzI, abs_mul, show 1 - 2 * s.re = -(2 * d) by unfold d; ring,
      abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * d)]
    calc
      d ≤ 2 * d * 1 := by linarith only [hd]
      _ ≤ _ := mul_le_mul_of_nonneg_left hIm (by positivity)
  · rw [norm_mul, pow_two]
    have h₁ : ‖s‖ ≤ q := le_add_of_nonneg_left zero_le_one
    have h₂ : ‖1 - s‖ ≤ q := (norm_sub_le _ _).trans_eq (by simp [q])
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (zero_le_one.trans hq)

theorem middle_strip_graph_component_bound (K q d a b : ℝ)
    (hK : 0 ≤ K) (hq : 1 ≤ q) (hd : 0 < d) (hd2 : d ≤ 2) (ha : a ≤ K * q / d)
    (hb : b ≤ q ^ 2 * (K * q / d) + K * q) :
    max a b ≤ 3 * K * q ^ 3 / d := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hqp : q ≤ q ^ 3 := le_self_pow₀ hq (by decide)
  apply max_le
  · refine ha.trans (div_le_div_of_nonneg_right ?_ hd.le)
    calc
      K * q ≤ K * q ^ 3 := mul_le_mul_of_nonneg_left hqp hK
      _ ≤ _ := by nlinarith only [mul_nonneg hK (show 0 ≤ q ^ 3 by positivity)]
  · refine hb.trans ((le_div_iff₀ hd).mpr ?_)
    have hFsmall : K * q * d ≤ 2 * (K * q ^ 3) := by
      calc
        _ ≤ K * q * 2 := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hK hq0)
        _ ≤ K * q ^ 3 * 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp hK) (by norm_num)
        _ = _ := mul_comm _ _
    calc
      _ = K * q ^ 3 + K * q * d := by field_simp [hd.ne']
      _ ≤ _ := by linarith only [hFsmall]

theorem middle_strip_readout_bound (K q d L a : ℝ) (hq : 1 ≤ q) (hd : 0 < d)
    (hd2 : d ≤ 2) (ha : a ≤ L * (3 * K * q ^ 3 / d) + 1) :
    a ≤ (3 * L * K + 2) * q ^ 3 / d := by
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq
  refine ha.trans ((le_div_iff₀ hd).mpr ?_)
  calc
    _ = (3 * L * K) * q ^ 3 + d := by field_simp [hd.ne']
    _ ≤ _ := by linarith only [hd2, hq3,
      show (3 * L * K + 2) * q ^ 3 = (3 * L * K) * q ^ 3 + 2 * q ^ 3 by ring]

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
