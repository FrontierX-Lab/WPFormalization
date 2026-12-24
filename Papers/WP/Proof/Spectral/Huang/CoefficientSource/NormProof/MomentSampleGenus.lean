import Mathlib

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.CoefficientComposite

/-- A genus choice common to the first i+1 positive cusp counts. Its size is
polynomial in the sum of the target coefficient index and test degree. -/
def momentSampleGenus (c Q i : ℕ) : ℕ := (8 * (c * (Q + i + 1) * (i + 2))) ^ (c + 1)

/-- Explicit mesh, monomial residual and geometric trace budgets on all
integer genera at or above the common genus. -/
theorem momentSampleGenus_budget (c Q i n g : ℕ) (hc : 2 ≤ c) (hQ : 1 ≤ Q) (hi : 2 ≤ i)
    (hn : n ≤ i + 1) (hg : momentSampleGenus c Q i ≤ g) :
    3 ≤ g ∧ n * Q ^ 2 ≤ g ∧ 8 * (Q + i) ^ 2 ≤ momentSampleGenus c Q i ∧
      (7 : ℝ) * ((c * (Q + i + 1) * (n + 1) : ℕ) : ℝ) ^ c ≤ (g : ℝ) := by
  let q := Q + i + 1
  let u := c * q * (i + 2)
  let K := momentSampleGenus c Q i
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hu : q ≤ u := by
    dsimp [u]
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hN : n ≤ q := by dsimp [q]; omega
  have hD : Q + i ≤ q := by dsimp [q]; omega
  have hK : 8 * q ^ 3 ≤ K := by
    have hbase : 8 * q ≤ 8 * u := Nat.mul_le_mul_left _ hu
    have hpow₁ := Nat.pow_le_pow_left hbase 3
    have hpow₂ := Nat.pow_le_pow_right (show 1 ≤ 8 * u by omega) (show 3 ≤ c + 1 by omega)
    change (8 * u) ^ 3 ≤ K at hpow₂
    exact (show 8 * q ^ 3 ≤ (8 * q) ^ 3 by
      rw [mul_pow]
      exact Nat.mul_le_mul_right (q ^ 3) (by decide)).trans (hpow₁.trans hpow₂)
  have hQq : Q ≤ q := by dsimp [q]; omega
  have hGrow : n * Q ^ 2 ≤ q ^ 3 := by
    calc
      _ ≤ q * q ^ 2 := Nat.mul_le_mul hN (Nat.pow_le_pow_left hQq 2)
      _ = q ^ 3 := by ring
  have hMesh : 8 * (Q + i) ^ 2 ≤ 8 * q ^ 3 := by
    exact Nat.mul_le_mul_left 8 ((Nat.pow_le_pow_left hD _).trans
      (Nat.pow_le_pow_right hq (by omega)))
  have hs : c * (Q + i + 1) * (n + 1) ≤ u := by
    dsimp [u, q]
    exact Nat.mul_le_mul_left _ (by omega)
  have hM : 7 * u ^ c ≤ K := by
    have hu₁ : 7 ≤ 8 * u := by omega
    have huu : u ≤ 8 * u := by omega
    have hm := Nat.mul_le_mul hu₁ (Nat.pow_le_pow_left huu c)
    change _ ≤ (8 * u) ^ (c + 1)
    rw [pow_succ, mul_comm ((8 * u) ^ c)]
    exact hm
  have hK₁ : 3 ≤ K := by
    have hh : 1 ≤ q ^ 3 := by simpa only [one_pow] using Nat.pow_le_pow_left hq 3
    omega
  exact ⟨hK₁.trans hg, hGrow.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (hK.trans hg)), hMesh.trans hK, by
    exact_mod_cast ((Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hs c)).trans (hM.trans hg))⟩

/-- The source monomial conversion factor and normalized expansion residual
are absorbed at the same sample genus. -/
theorem momentSample_remainder_ratio (c Q i n g : ℕ) (hc : 2 ≤ c) (hQ : 1 ≤ Q) (hi : 2 ≤ i)
    (hn : n ≤ i + 1) (hg : momentSampleGenus c Q i ≤ g) :
    (7 : ℝ) ^ Q * ((c * (Q + i + 1) * (n + 1) : ℕ) : ℝ) ^ (c * (Q + i + 1)) /
      (g : ℝ) ^ (Q + i + 1) ≤ 1 := by
  let q := Q + i + 1
  let u : ℝ := (c * q * (n + 1) : ℕ)
  obtain ⟨hg₃, _, _, hV⟩ := momentSampleGenus_budget c Q i n g hc hQ hi hn hg
  have hg₀ : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  change (7 : ℝ) ^ Q * u ^ (c * q) / (g : ℝ) ^ q ≤ 1
  apply (div_le_iff₀ (pow_pos hg₀ q)).2
  rw [one_mul, pow_mul]
  calc
    _ ≤ (7 : ℝ) ^ q * (u ^ c) ^ q := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (show Q ≤ q by dsimp [q]; omega)) (by positivity)
    _ = (7 * u ^ c) ^ q := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hV q

end WP.V5.Spectral.CoefficientComposite
