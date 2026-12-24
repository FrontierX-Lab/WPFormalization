import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteIndex

/-! Both growth restrictions hold eventually in the grid exponent, uniformly in the window. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

def MeshSmall (A K k : ℕ) (U : ℤ) (j : ℕ) : Prop :=
  202 * (A : ℝ) * (3 / 4 : ℝ) ^ j ≤ 1 ∧
    128 * K * gridFactor A k * (11 / 15 : ℝ) ^ j ≤ 1 ∧
    4096 * K * A * (U : ℝ) * (44 / 45 : ℝ) ^ j ≤ 1

theorem site_small (A K k : ℕ) (U : ℤ) : ∀ᶠ j in atTop, MeshSmall A K k U j := by
  have ht (c : ℝ) {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a < 1) :
      ∀ᶠ j : ℕ in atTop, c * a ^ j ≤ 1 := by
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul c
    rw [mul_zero] at he
    exact he.eventually (ge_mem_nhds zero_lt_one)
  exact (ht _ (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).and
    ((ht _ (by norm_num : (0 : ℝ) ≤ 11 / 15) (by norm_num)).and
      (ht _ (by norm_num : (0 : ℝ) ≤ 44 / 45) (by norm_num)))

theorem MeshSmall.bounds (h : MeshSmall A K k U j)
    (hA : 0 < A) (hU : 0 < U) (N : ℕ) :
    gridFactor A k * (4 * (siteLimit K (siteScale j N) j : ℝ)) ≤ N ∧
      4 * (U : ℝ) * siteLimit K (siteScale j N) j ≤ (3 / 2 : ℝ) ^ j * gridWidth A j N := by
  have hv : 0 ≤ gridFactor A k := by unfold gridFactor; positivity
  have hs := site_scale_bound K N j
  constructor
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
      (show (0 : ℝ) ≤ 4 by norm_num)) hv).trans ?_
    have := mul_le_mul_of_nonneg_right h.2.1 (Nat.cast_nonneg (α := ℝ) N)
    linarith only [this]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  have ht := mul_le_mul_of_nonneg_right h.2.2
    (show 0 ≤ (N : ℝ) * (3 / 4 : ℝ) ^ j by positivity)
  have hh : (44 / 45 : ℝ) ^ j * (3 / 4 : ℝ) ^ j = (11 / 15 : ℝ) ^ j := by
    rw [← mul_pow]; norm_num
  have hr : (3 / 2 : ℝ) ^ j * gridWidth A j N =
      (N : ℝ) * (3 / 4 : ℝ) ^ j / (32 * A) := by
    rw [gridWidth, show (3 / 4 : ℝ) = 3 / 2 / 2 by norm_num, div_pow (3 / 2 : ℝ)]
    field_simp
  rw [hr, le_div_iff₀ (by positivity), ← hh]
  linarith only [ht]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
