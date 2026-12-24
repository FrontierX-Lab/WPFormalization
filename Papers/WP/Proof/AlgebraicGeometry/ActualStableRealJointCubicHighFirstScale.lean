import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstData

/-! Scaling inequalities for arbitrary slow and fast derivatives. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.MeasuredCut

open Physical Physical.Weak

theorem high_profile (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s x : ℝ, 0 < s → ‖iteratedDeriv k (rise s) x‖ * s ^ k ≤ A := by
  cases k with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro s x _
    rw [pow_zero,mul_one,iteratedDeriv_zero,rise,Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  | succ k =>
    obtain ⟨A,hA,h⟩ := order_rise_cost (k + 1)
    refine ⟨2 ^ (k + 1) * A,by positivity,?_⟩
    intro s x hs
    by_cases hx : x ∈ Set.Ioo (s / 2) (3 * s)
    · have ht := pow_le_pow_left₀ hs.le (show s ≤ 2 * x by linarith [hx.1]) (k + 1)
      rw [mul_pow] at ht
      refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h _ _ hs hx) (by positivity)
    rw [order_rise_off hs hx k,norm_zero,zero_mul]
    positivity

theorem high_band_cost (p q : ℕ) {s m d e c A b : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hl : m ≤ 3 * s)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hdm : d * m ^ (p + 1) ≤ A) (he : e ≤ m ^ (2 * (q + 1) + p + 2) * b) :
    c * d * e ≤ s ^ (2 * (q + 1) + 1) * ((3 ^ (2 * (q + 1) + 1) * (c * A)) * b) := by
  have hA := (mul_nonneg hd (pow_nonneg hm.le _)).trans hdm
  let r := 2 * (q + 1) + 1
  rw [show 2 * (q + 1) + p + 2 = r + (p + 1) by unfold r; omega,pow_add] at he
  calc
    _ ≤ c * d * (m ^ r * m ^ (p + 1) * b) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hc hd)
    _ = m ^ r * (c * (d * m ^ (p + 1)) * b) := by ring
    _ ≤ (3 * s) ^ r * (c * A * b) := by gcongr
    _ = s ^ r * (3 ^ r * (c * A) * b) := by rw [mul_pow]; ring

theorem high_pair_cost (p q k : ℕ) (hk : k ≤ p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s x m t : ℝ), 0 < s → s ≤ 1 →
      m ∈ Set.Ioo (s ^ 2 / 2) (3 * s ^ 2) → 0 ≤ t →
        ‖iteratedDeriv k (rise s) x‖ *
        (‖iteratedDeriv (q + 2) (rise (s ^ 2)) m‖ * (m ^ (q + p + 1 + 2) * t)) ≤
          s * (A * t) := by
  obtain ⟨A,hA,ha⟩ := high_profile k
  obtain ⟨B,hB,hb⟩ := order_rise_cost (q + 2)
  refine ⟨A * B * 3 ^ (p + 1),by positivity,?_⟩
  intro s x m t hs hs' hm ht
  let u := ‖iteratedDeriv k (rise s) x‖
  let v := ‖iteratedDeriv (q + 2) (rise (s ^ 2)) m‖
  have hu : u * s ^ p ≤ A := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hs.le hs' hk) (norm_nonneg _)).trans (ha s x hs)
  have hv : v * m ^ (q + 2) ≤ B := hb _ _ (pow_pos hs 2) hm
  have hm' : m ≤ 3 * s := hm.2.le.trans (by nlinarith)
  have hm₀ : 0 < m := (by positivity : 0 < s ^ 2 / 2).trans hm.1
  rw [show q + p + 1 + 2 = q + 2 + (p + 1) by omega,pow_add]
  calc
    _ = u * (v * m ^ (q + 2)) * m ^ (p + 1) * t := by unfold u v; ring
    _ ≤ u * B * (3 * s) ^ (p + 1) * t := by gcongr
    _ = (u * s ^ p) * (s * (B * 3 ^ (p + 1) * t)) := by rw [mul_pow,pow_succ s]; ring
    _ ≤ A * (s * (B * 3 ^ (p + 1) * t)) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.MeasuredCut
