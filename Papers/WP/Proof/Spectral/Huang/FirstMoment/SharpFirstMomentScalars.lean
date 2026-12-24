import Papers.WP.Proof.Spectral.Huang.FirstMoment.PrimitiveBounds
import Papers.WP.Proof.Spectral.Huang.Classical.SharpTracePrimitives

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SharpFirstMoment
open CriticalMeanProof DetectorProof Real Polynomial Set

lemma removed_area_source_bound (g n : ℕ) (hg : 3 ≤ g) (Y : ℝ) (hY : 1 ≤ Y) :
    0 ≤ surfaceArea g n - (n : ℝ) / Y ∧
    surfaceArea g n - (n : ℝ) / Y ≤ 4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ) := by
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hY0 : 0 < Y := by linarith
  have hnd : (n : ℝ) / Y ≤ n := (div_le_iff₀ hY0).mpr (by nlinarith)
  have hnd0 : 0 ≤ (n : ℝ) / Y := by positivity
  have hp := Real.pi_gt_three
  dsimp only [surfaceArea]
  constructor
  · nlinarith
  · nlinarith

lemma linear_degree_budget (g n Q : ℕ) (hg : 3 ≤ g) (hQ : 1 ≤ Q) :
    1 ≤ (g : ℝ) + (n : ℝ) * Q ∧ (g : ℝ) ≤ (g : ℝ) + (n : ℝ) * Q ∧
      (n : ℝ) * Q ≤ (g : ℝ) + (n : ℝ) * Q := by
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hQ0 : (0 : ℝ) ≤ Q := by exact_mod_cast (by omega : 0 ≤ Q)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnQ := mul_nonneg hn0 hQ0
  exact ⟨by linarith, by linarith, by linarith⟩

end WP.V5.Spectral.SharpFirstMoment
