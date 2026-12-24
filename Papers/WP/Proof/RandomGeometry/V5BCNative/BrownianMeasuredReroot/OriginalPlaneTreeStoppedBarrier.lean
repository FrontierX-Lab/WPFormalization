import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTruncatedRate

/-! An affine correction of the one-sided harmonic barrier lets us work
between the two levels 2b and 4b. The value at 3b gains a fixed factor. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def layerRatio (p : ℝ) (b : ℤ) : ℝ :=
  ((2 * (b : ℝ) + 1) / (3 * b + 1)) ^ p

def layerSlope (p : ℝ) (b : ℤ) : ℝ := (1 - layerRatio p b) * hitMass (4 * b) / b

def layerBarrier (p : ℝ) (b x : ℤ) : ℝ :=
  barrier p (2 * b) x + ((x : ℝ) - 2 * b) * layerSlope p b

def layerRate (p : ℝ) : ℝ := (3 + (3 / 4 : ℝ) ^ p) / 4

variable {b x : ℤ} {p : ℝ}

theorem layerRate_bounds (hp : 0 < p) : 0 < layerRate p ∧ layerRate p < 1 := by
  unfold layerRate
  refine ⟨by positivity, ?_⟩
  linarith only [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) hp]

private theorem barrier_ratio (hb : 0 < b) (hx : 0 ≤ x) :
    barrier p (2 * b) x =
      hitMass x * ((2 * (b : ℝ) + 1) / (x + 1)) ^ p := by
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  rw [barrier, spineFactor, spineFactor]
  push_cast
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    Real.div_rpow (by positivity) (by positivity)]
  simp only [div_eq_mul_inv, inv_inv]
  ring

theorem layerRatio_le (hp : 0 ≤ p) (hb : 0 < b) : layerRatio p b ≤ (3 / 4 : ℝ) ^ p := by
  apply Real.rpow_le_rpow (by positivity) _ hp
  rw [div_le_iff₀ (by positivity)]
  have h : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  linarith

theorem layerSlope_nonneg (hp : 0 ≤ p) (hb : 0 < b) : 0 ≤ layerSlope p b := by
  have hh := (layerRatio_le hp hb).trans
    (Real.rpow_le_one (by norm_num) (by norm_num) hp)
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hh) (hit_nonneg _)) (by positivity)

theorem layerBarrier_nonneg (hp : 0 ≤ p) (hb : 0 < b) (hx : 2 * b ≤ x) :
    0 ≤ layerBarrier p b x := by
  have ht : 2 * (b : ℝ) ≤ x := by exact_mod_cast hx
  exact add_nonneg (barrier_nonneg (by omega) (by omega))
    (mul_nonneg (sub_nonneg.mpr ht) (layerSlope_nonneg hp hb))

theorem layerBarrier_left (hp : 0 ≤ p) (hb : 0 < b) :
    hitMass (2 * b) ≤ layerBarrier p b (2 * b) := by
  simpa [layerBarrier] using (barrier_boundary hp (show 0 ≤ 2 * b by omega) le_rfl)

theorem layerBarrier_right (hp : 0 ≤ p) (hb : 0 < b) :
    hitMass (4 * b) ≤ layerBarrier p b (4 * b) := by
  have h : layerRatio p b ^ 2 ≤ ((2 * (b : ℝ) + 1) / (4 * b + 1)) ^ p := by
    rw [layerRatio, Real.rpow_pow_comm (by positivity)]
    apply Real.rpow_le_rpow (sq_nonneg _) _ hp
    field_simp
    nlinarith [sq_nonneg (b : ℝ)]
  have hc : ((↑(4 * b) : ℝ) - 2 * b) * layerSlope p b =
      2 * (1 - layerRatio p b) * hitMass (4 * b) := by
    rw [layerSlope]
    push_cast
    field_simp
    ring
  rw [layerBarrier, hc, barrier_ratio hb (by omega)]
  push_cast
  have hr := mul_le_mul_of_nonneg_left h (hit_nonneg (4 * b))
  have ht := mul_nonneg (hit_nonneg (4 * b)) (sq_nonneg (1 - layerRatio p b))
  linarith only [hr, ht]

private theorem hit_layer_ratio (hb : 0 < b) :
    hitMass (4 * b) ≤ 3 / 4 * hitMass (3 * b) := by
  rw [hit_formula (by omega), hit_formula (by omega)]
  push_cast
  have h : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  field_simp
  nlinarith

theorem layerBarrier_center (hp : 0 ≤ p) (hb : 0 < b) :
    layerBarrier p b (3 * b) ≤ layerRate p * hitMass (3 * b) := by
  have hc : ((↑(3 * b) : ℝ) - 2 * b) * layerSlope p b =
      (1 - layerRatio p b) * hitMass (4 * b) := by
    rw [layerSlope]
    push_cast
    field_simp
    ring
  have hh := layerRatio_le hp hb
  have hu := hh.trans (Real.rpow_le_one (by norm_num) (by norm_num) hp)
  have hv := mul_le_mul_of_nonneg_left (hit_layer_ratio hb) (sub_nonneg.mpr hu)
  have hw := mul_le_mul_of_nonneg_right hh (hit_nonneg (3 * b))
  rw [layerBarrier, hc, barrier_ratio hb (by omega), layerRate]
  rw [Int.cast_mul, Int.cast_ofNat]
  change hitMass (3 * b) * layerRatio p b + _ ≤ _
  linarith only [hv, hw]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
