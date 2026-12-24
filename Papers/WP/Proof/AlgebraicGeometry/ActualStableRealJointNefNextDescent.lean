import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextScore

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- A one-sided comparison for the scaled ratios of differences. -/
theorem descent_step {a c B x y e K L : ℝ}
    (hA : c - a = B) (h₀ : 0 ≤ y) (h₁ : y < 1)
    (hE : y ≤ e) (hK : L ≤ K)
    (hscale : K * x ≤ a - B - 4)
    (hs : y * (a + (1 - x) * K) = a)
    (hdrop : 0 < B → B * e ≤ (1 - e) * (K - L)) :
    c + (1 - y) * L < a + (1 - x) * K := by
  have hB : B ≤ (1 - y) * (B + (K - L)) := by
    rcases lt_or_ge 0 B with hb|hb
    · nlinarith only [hdrop hb, mul_le_mul_of_nonneg_left hE hb.le,
        mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hK)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos h₀ hb,
      mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr hK)]
  have h₂ : B + (K - L) < a + (1 - x) * K - L := by linarith
  have h₃ := hB.trans_lt (mul_lt_mul_of_pos_left h₂ (sub_pos.mpr h₁))
  linarith

theorem descent_ratios {p q r a c B : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : 0 < a)
    (hA : c - a = B)
    (h : if 0 < B then B * p ^ 2 * q ≤ max (q - p) 0 * (a * q ^ 2 - c * p * r)
      else p * r ≤ q ^ 2) :
    p / q ≤ q / r ∧ c * r / q ≤ a * q / p ∧
      (0 < B → B * (p / q) ≤ (1 - p / q) * (a * q / p - c * r / q)) := by
  split at h
  · rename_i hb
    have h₁ := lt_of_lt_of_le (by positivity : 0 < B * p ^ 2 * q) h
    have h₂ := pos_of_mul_pos_right h₁ (le_max_right _ _)
    have h₃ := pos_of_mul_pos_left h₁ h₂.le
    have hv : 0 < q - p := (lt_max_iff.mp h₃).resolve_right (lt_irrefl _)
    rw [max_eq_left hv.le] at h
    constructor
    · apply (div_le_div_iff₀ hq hr).mpr
      apply (mul_le_mul_iff_right₀ ha).mp
      nlinarith only [h₂, mul_pos (show 0 < c - a by linarith) (mul_pos hp hr)]
    refine ⟨(div_le_div_iff₀ hq hp).mpr (by linarith), fun _ => ?_⟩
    field_simp
    convert h using 1
    ring
  · rename_i hb
    have h₁ : c ≤ a := by linarith
    refine ⟨(div_le_div_iff₀ hq hr).mpr (by linarith),
      (div_le_div_iff₀ hq hp).mpr ?_, fun h' => (hb h').elim⟩
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos hp hr).le,
      mul_le_mul_of_nonneg_left h ha.le]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
