import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteCap

/-! Choose a common prefactor for the scaled radius and the initial height. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

def gridFactor (A k : ℕ) : ℝ := 32 * A * 2 ^ k

def siteConstant (A k : ℕ) : ℝ := 202 * A + 2 * gridFactor A k + k

theorem siteConstants (A : ℕ) (hk : 1 ≤ k) :
    0 < siteConstant A k ∧ 202 * A ≤ siteConstant A k ∧
    2 * gridFactor A k ≤ siteConstant A k := by
  have h : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold siteConstant gridFactor
  exact ⟨by positivity, by linarith [show 0 ≤ (A : ℝ) * 2 ^ k by positivity],
    by linarith [Nat.cast_nonneg (α := ℝ) A]⟩

theorem radius_scale (hA : 0 < A) (hK : 0 < K) (hW : 1 ≤ gridWidth A j N)
    (hN : 2 ≤ (N : ℝ) * (2 / 3 : ℝ) ^ j) :
    (siteRadius A j N : ℝ) ≤ 202 * (A : ℝ) * K * siteScale j N * (3 / 4 : ℝ) ^ j := by
  have h₁ : (N : ℝ) * (2 / 3 : ℝ) ^ j < (siteScale j N : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₃ : (N : ℝ) * (2 / 3 : ℝ) ^ j ≤ 2 * K * siteScale j N := by
    nlinarith only [h₁, hN, h₂, Nat.cast_nonneg (α := ℝ) (siteScale j N)]
  refine (site_radius_bounds hA hW).2.1.trans ?_
  calc
    _ = 101 * (A : ℝ) * ((N : ℝ) * (2 / 3 : ℝ) ^ j) * (3 / 4 : ℝ) ^ j := by
      have he : (2 / 3 : ℝ) ^ j * (3 / 4 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ := by
        rw [← mul_pow, show (2 / 3 : ℝ) * (3 / 4) = 2⁻¹ by norm_num, inv_pow]
      rw [div_eq_mul_inv, ← he]
      ring
    _ ≤ 101 * (A : ℝ) * (2 * K * siteScale j N) * (3 / 4 : ℝ) ^ j := by gcongr
    _ = _ := by ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
