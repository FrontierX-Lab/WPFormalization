import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTruncatedHit

/-! The loss on a finite band of scales is exponentially small in the
number of separated scales in that band. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {L B Y x : ℤ} {p M c : ℝ} {j N : ℕ}

theorem hit_window (hx : 0 ≤ x) (hn : 0 < N)
    (hsize : (N : ℝ) ≤ M * (x + 1)) :
    hitMass x ≤ 4 * M ^ 2 / (N : ℝ) ^ 2 := by
  rw [hit_formula hx]
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ N by positivity) hsize 2
  field_simp
  nlinarith [mul_nonneg (sq_nonneg M) (show 0 ≤ (x : ℝ) + 1 by positivity)]

theorem gateLoss_rate (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < M) (hc : 0 ≤ c) (hc' : c < 1)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hr : ((L : ℝ) + 1) / (B + 1) ≤ M * c ^ j)
    (hr' : ((B : ℝ) + 2) / (Y + 1) ≤ M * c ^ j) :
    gateLoss p L B Y ≤ (M ^ p + M ^ 2) * (c ^ p) ^ j := by
  have h₁ := Real.rpow_le_rpow (by positivity) hr hp
  rw [Real.mul_rpow hm.le (pow_nonneg hc _), ← Real.rpow_natCast_mul hc,
    mul_comm (j : ℝ) p, Real.rpow_mul_natCast hc] at h₁
  rw [gateLoss, add_mul]
  refine add_le_add h₁ ?_
  have h₂ := pow_le_pow_left₀ (by positivity) hr' 2
  rw [mul_pow, pow_right_comm] at h₂
  have h₃ : c ^ (2 : ℕ) ≤ c ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hc hc'.le hp (by norm_num; linarith)
  exact h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg c) h₃ _)
    (sq_nonneg M))

def BandBound (S : ∀ n, Finset (PlaneLabelledTree n)) (N j : ℕ) (M c p : ℝ) : Prop :=
  ∃ (Q : ℤ → Forest → Prop) (x L B Y : ℤ), 0 ≤ L ∧ L ≤ B ∧ B ≤ x ∧ 0 ≤ Y ∧
    (N : ℝ) ≤ M * (x + 1) ∧
    ((L : ℝ) + 1) / (B + 1) ≤ M * c ^ j ∧
    ((B : ℝ) + 2) / (Y + 1) ≤ M * c ^ j ∧
    (∀ y : ℤ, L < y → y ≤ Y → ∀ n, restrictedTotal (Q y) n ≤ 2 - 12 * p / (y : ℝ) ^ 2) ∧
    ∀ m ∈ window N, ∀ t ∈ S m, survives Q L (originalPlaneSpatialTree t) x

theorem band_window (S : ∀ n, Finset (PlaneLabelledTree n))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < M) (hc : 0 ≤ c) (hc' : c < 1)
    (hn : 0 < N) (h : BandBound S N j M c p) :
    ∑ m ∈ window N, sizeMass m * treeFrequency (S m) ≤
      4 * M ^ 2 * (M ^ p + M ^ 2) * (c ^ p) ^ j / (N : ℝ) ^ 2 := by
  obtain ⟨Q, x, L, B, Y, hL, hB, hx, hY, hsize, hr, hr', hQ, hS⟩ := h
  have hu := window_gate S (window N) Q hp hp' hL hY hQ hB hx hS
  have hv := gateLoss_rate hp hp' hm hc hc' hL (hL.trans hB) hY hr hr'
  have hw := hit_window ((hL.trans hB).trans hx) hn hsize
  exact (hu.trans (mul_le_mul hv hw (hit_nonneg x) (by positivity))).trans_eq (by ring)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
