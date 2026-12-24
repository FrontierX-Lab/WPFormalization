import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteAsymptotic

/-! For each mesh exponent the size window eventually admits the prescribed initial scale. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

def SiteReady (A j N B n₀ : ℕ) : Prop :=
  0 < N ∧ (B : ℝ) + 2 ≤ gridWidth A j N ∧
  2 ≤ (N : ℝ) * (2 / 3 : ℝ) ^ j ∧ n₀ ≤ siteScale j N

theorem site_ready (hA : 0 < A) (j B n₀ : ℕ) : ∀ᶠ N in atTop, SiteReady A j N B n₀ := by
  have h₁ : Tendsto (fun N => gridWidth A j N) atTop atTop := by
    simp only [gridWidth, div_eq_mul_inv]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h₂ : Tendsto (fun N : ℕ => (N : ℝ) * (2 / 3 : ℝ) ^ j) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    h₁.eventually (eventually_ge_atTop (B + 2 : ℝ)), h₂.eventually (eventually_ge_atTop 2),
    h₂.eventually (eventually_ge_atTop (n₀ : ℝ))] with N hn hw h₃ h₄
  exact ⟨hn, hw, h₃, Nat.le_floor h₄⟩

theorem SiteReady.width {n₀ : ℕ} (h : SiteReady A j N B n₀) : 1 ≤ gridWidth A j N := by
  linarith only [h.2.1, Nat.cast_nonneg (α := ℝ) B]

theorem SiteReady.first {n₀ : ℕ} (h : SiteReady A j N B n₀) : 1 ≤ siteScale j N := by
  apply Nat.le_floor
  norm_num
  exact one_le_two.trans h.2.2.1

theorem SiteReady.limit {n₀ : ℕ} (h : SiteReady A j N B n₀) (hK : 0 < K) :
    1 ≤ siteLimit K (siteScale j N) j := by
  have : 0 < siteScale j N := h.first
  unfold siteLimit
  exact Nat.succ_le_of_lt (by positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
