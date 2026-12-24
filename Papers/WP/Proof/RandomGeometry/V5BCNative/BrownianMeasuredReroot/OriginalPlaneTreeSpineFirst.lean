import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineFloor

/-! Damping on the first-passage spine. The ratio estimate uses a
power strictly below one and an exact harmonic identity. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def spineFactor (p : ℝ) (x : ℤ) : ℝ := ((x : ℝ) + 1) ^ (-p)

theorem factor_pos {p : ℝ} {x : ℤ} (hx : 0 ≤ x) : 0 < spineFactor p x := by
  have : (0 : ℝ) ≤ x := by exact_mod_cast hx
  unfold spineFactor
  positivity

private theorem ratio {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    spineFactor p y ≤ (1 + (((x : ℝ) + 1) / (y + 1) - 1) * p) * spineFactor p x := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have h := Real.geom_mean_le_arith_mean2_weighted hp
    (sub_nonneg.mpr hp')
    (show (0 : ℝ) ≤ (x + 1 : ℝ) / (y + 1) by positivity) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one] at h
  rw [← div_le_iff₀ (factor_pos hx), spineFactor, spineFactor, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), inv_div_inv, ← Real.div_rpow (by positivity) (by positivity)]
  linarith only [h]

theorem hit_harmonic {x : ℤ} (hx : 0 < x) :
    2 * (∑ i : Fin 3, hitMass (offspring x i)) +
      (∑ i : Fin 3, base (offspring x i - 1)) * hitMass x = 12 * hitMass x := by
  have hh := base_recursion (x - 1)
  have he (i : Fin 3) : offspring (x - 1) i = offspring x i - 1 := by unfold offspring; omega
  simp only [atom, ite_eq_left (show 0 ≤ x - 1 by omega), he] at hh
  simp only [hitMass, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith only [hh]

private theorem shift_cost {x : ℤ} (hx : 0 < x) :
    hitMass (x - 1) / x - hitMass (x + 1) / (x + 2) ≤ 6 * hitMass x / (x : ℝ) ^ 2 := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  rw [hit_formula (show 0 ≤ x - 1 by omega), hit_formula (show 0 ≤ x + 1 by omega),
    hit_formula hx.le]
  push_cast
  rw [sub_add_cancel, show (x : ℝ) - 1 + 2 = x + 1 by ring]
  field_simp
  linarith

theorem far_tail {x : ℤ} (hx : 0 < x) : 1 / (3 * (x : ℝ) ^ 2) ≤ hitMass (2 * x) := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have : (0 : ℝ) < x := by linarith
  rw [hit_formula (by omega)]
  push_cast
  field_simp
  nlinarith

theorem move_cost {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {x : ℤ} (hx : 0 < x) :
    (∑ i : Fin 3, hitMass (offspring x i) * spineFactor p (offspring x i)) ≤
      ((∑ i : Fin 3, hitMass (offspring x i)) + 6 * p * hitMass x / (x : ℝ) ^ 2) *
        spineFactor p x := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h₁ := ratio hp hp' hx.le (show 0 ≤ x - 1 by omega)
  have h₂ := ratio hp hp' hx.le (show 0 ≤ x + 1 by omega)
  push_cast at h₁ h₂
  rw [sub_add_cancel, show ((x : ℝ) + 1) / x - 1 = 1 / x by field_simp; ring] at h₁
  rw [show ((x : ℝ) + 1) / (x + 1 + 1) - 1 = -(1 / (x + 2)) by field_simp; ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (hit_nonneg (x - 1))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (hit_nonneg (x + 1))
  have h₅ := mul_le_mul_of_nonneg_right (shift_cost hx)
    (mul_nonneg hp (factor_pos (p := p) hx.le).le)
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [offspring, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show x + (↑(2 : ℕ) : ℤ) - 1 = x + 1 by omega]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, add_sub_cancel_right]
  simp only [div_eq_mul_inv] at h₃ h₄ h₅ ⊢
  linarith only [h₃, h₄, h₅]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
