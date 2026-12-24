import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailTerm

/-! An auxiliary small radius for every fast-axis derivative order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.MeasuredCut

open Physical Physical.Weak Set

def highRadius (q : ℕ) (s : ℝ) : ℝ := (s ^ 2 / 2) ^ (q + 1)

def highFactor (q : ℕ) : ℝ := 18 ^ ((q + 1) * 6)

theorem high_radius_bounds (q : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    0 < highRadius q s ∧ highRadius q s ≤ s ^ 2 / 2 ∧ highRadius q s ≤ 1 := by
  have ht : s ^ 2 / 2 ≤ 1 := by nlinarith
  have he := pow_le_pow_of_le_one (by positivity : 0 ≤ s ^ 2 / 2) ht
    (show 1 ≤ q + 1 by omega)
  rw [pow_one] at he
  exact ⟨by unfold highRadius; positivity, he, he.trans ht⟩

theorem high_radius_scale (q : ℕ) {s m : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hm : 0 < m) (hm' : m ≤ 3 * s) {k : ℕ} (hk : k ≤ 6) :
    m ^ (12 * (q + 1)) ≤ highFactor q * highRadius q s ^ k := by
  obtain ⟨hp,_,ht⟩ := high_radius_bounds q hs hs'
  have he : m ^ 2 ≤ 18 * (s ^ 2 / 2) := by nlinarith
  calc
    _ = (m ^ 2) ^ ((q + 1) * 6) := by rw [← pow_mul]; ring_nf
    _ ≤ (18 * (s ^ 2 / 2)) ^ ((q + 1) * 6) := pow_le_pow_left₀ (sq_nonneg _) he _
    _ = highFactor q * highRadius q s ^ 6 := by rw [mul_pow,highFactor,highRadius,← pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le ht hk)
      (by unfold highFactor; positivity)

theorem high_rise_left {s x : ℝ} (hs : 0 < s) (hx : x ≤ s / 2) (k : ℕ) :
    iteratedDeriv k (rise s) x = 0 := by
  cases k with
  | zero => rw [iteratedDeriv_zero, rise_left hs (hx.trans (half_le_self hs.le))]
  | succ j => exact order_rise_off hs (fun h => hx.not_gt h.1) j

theorem high_rise_cost (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s x : ℝ), 0 < s →
      ‖iteratedDeriv k (rise s) x‖ * (s / 2) ^ k ≤ A := by
  cases k with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro s x _
    rw [iteratedDeriv_zero,pow_zero,mul_one,rise,Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  | succ j =>
    obtain ⟨A,hA,h⟩ := order_rise_cost (j + 1)
    refine ⟨A,hA,?_⟩
    intro s x hs
    by_cases hx : x ∈ Ioo (s / 2) (3 * s)
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hs).le hx.1.le _)
        (norm_nonneg _)).trans (h s x hs hx)
    rw [order_rise_off hs hx, norm_zero, zero_mul]
    exact hA

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.MeasuredCut
