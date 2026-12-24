import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepTrapScan

/-! Explicit costs for the depth event and the discarded descendants. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {x : ℤ}

theorem reserve (hx : 3000000 ≤ x) :
    3 / (x : ℝ) ^ 2 < hitMass (x + x / 10) := by
  have hp : (3000000 : ℝ) ≤ x := by exact_mod_cast hx
  have h₀ : (0 : ℝ) < x := by linarith
  have h₁ : (0 : ℝ) ≤ ↑(x / 10) := by exact_mod_cast (show 0 ≤ x / 10 by omega)
  have h₂ : 10 * (↑(x / 10) : ℝ) ≤ x := by
    exact_mod_cast (show 10 * (x / 10) ≤ x by omega)
  rw [hit_formula (by omega)]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hh : ((x : ℝ) + ↑(x / 10) + 1) * ((x : ℝ) + ↑(x / 10) + 2) ≤
      (111 / 100 * (x : ℝ)) * (111 / 100 * (x : ℝ)) := by
    gcongr <;> linarith
  linarith only [hh, pow_pos h₀ 2]

theorem small_tail (hx : 3000000 ≤ x) : hitMass (x / 10) ≤ 400 / (x : ℝ) ^ 2 := by
  have hp : (3000000 : ℝ) ≤ x := by exact_mod_cast hx
  have h₀ : (0 : ℝ) < x := by linarith
  have h₁ : (0 : ℝ) ≤ ↑(x / 10) := by exact_mod_cast (show 0 ≤ x / 10 by omega)
  have h₂ : (x : ℝ) ≤ 10 * (↑(x / 10) + 1 : ℝ) := by
    exact_mod_cast (show x ≤ 10 * (x / 10 + 1) by omega)
  rw [hit_formula (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ h₀.le h₂ 2, h₁]

theorem deep_budget {H : ℕ} (hx : 3000000 ≤ x) (hh : (H : ℤ) ≤ x) :
    ((H : ℝ) * hitMass (x / 10) + 4 / ((4095 : ℕ) + (2 : ℝ))) * hitMass (x / 10) ≤
      1 / (2 * (x : ℝ) ^ 2) := by
  have hp : (3000000 : ℝ) ≤ x := by exact_mod_cast hx
  have h₀ : (0 : ℝ) < x := by linarith
  have h₁ : (H : ℝ) ≤ x := by exact_mod_cast hh
  have ha := small_tail hx
  have hb : (H : ℝ) * hitMass (x / 10) ≤ 1 / 5000 := by
    refine (mul_le_mul h₁ ha (hit_nonneg _) h₀.le).trans ?_
    field_simp
    linarith
  have hc : (H : ℝ) * hitMass (x / 10) + 4 / ((4095 : ℕ) + (2 : ℝ)) ≤ 1 / 800 := by
    push_cast
    linarith only [hb]
  refine (mul_le_mul hc ha (hit_nonneg _) (by norm_num)).trans ?_
  exact le_of_eq (by ring_nf)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
