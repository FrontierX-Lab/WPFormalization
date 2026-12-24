import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.FixedNonseparatingCoefficient

/-! The one-handle coefficient estimate is identified with the ORIGINAL
actual WP volume ratio, keeping both factorial and dimension shifts. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma nonseparating_volume_coefficient_identity (P : PsiTheory)
    (g n : ℕ) (hg : 2 ≤ g) (hn : 1 ≤ n) :
    volumeModel P (g - 1) (n + 2) / volumeModel P g n =
      (1 / (2 * Real.pi ^ 2)) * ((n : ℝ) * ((n : ℝ) + 1) *
        realCoeff (iteratedDeriv 1 (Phi P (g - 1))) (n + 1) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) := by
  rw [marked_one_realCoeff_volume, marked_one_realCoeff_volume,
    Nat.sub_add_cancel hn, show n + 1 + 1 = n + 2 by omega]
  have hdim : dimension g n = dimension (g - 1) (n + 2) + 1 := by
    unfold dimension; omega
  rw [hdim, pow_succ]
  have hfact : ((n + 1).factorial : ℝ) =
      ((n : ℝ) + 1) * (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have hnfac : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ n => simp only [Nat.factorial_succ, Nat.add_sub_cancel]
    rw [Nat.factorial_succ, hnfac]
    push_cast
    ring
  rw [hfact]
  have hV := (diagonal_volume_pos_nonempty P g n hn (by unfold Stable; omega)).ne'
  have hp : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hV, hp, hnR, hnR1, hf]
  ring

theorem fixed_genus_nonseparating_volume_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 2 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      volumeModel P (g - 1) (n + 2) / volumeModel P g n ≤ C := by
  obtain ⟨C, hC, N, hN, hb⟩ := fixed_genus_one_handle_coefficient_bound P G g hg
  refine ⟨C / (2 * Real.pi ^ 2), by positivity, N, hN, ?_⟩
  intro n hn
  rw [nonseparating_volume_coefficient_identity P g n hg (hN.trans hn)]
  calc
    _ ≤ (1 / (2 * Real.pi ^ 2)) * C :=
      mul_le_mul_of_nonneg_left (hb n hn) (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
