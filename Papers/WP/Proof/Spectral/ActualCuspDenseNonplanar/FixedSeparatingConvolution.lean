import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.FixedNonseparatingCoefficient
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingVolumeSum

/-! The ENTIRE positive-genus convolution at fixed parent genus has its
actual Manin--Zograf power bound. Every cusp allocation, including both
endpoints, is retained. No separating-sum bound is an input. -/
noncomputable section
set_option autoImplicit false
universe u v
open scoped BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma fixed_genus_separating_term_weighted_upper (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g i : ℕ) (hg : 2 ≤ g) (hi : i < g - 1) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ,
      realCoeff (WP.RandomGeometry.primitiveSeparatingTerm P g i) n * xCritical ^ n ≤
        U * Real.rpow ((n : ℝ) + 1) ((5 * (g : ℝ) - 8) / 2) := by
  obtain ⟨U, _, hU, _, hu, _, _⟩ := fixed_genus_critical_coefficients_two_sided P G (i + 1)
  obtain ⟨V, _, hV, _, hv, _, _⟩ := fixed_genus_critical_coefficients_two_sided P G (g - (i + 1))
  let a : ℝ := (5 * ((i + 1 : ℕ) : ℝ) - 5) / 2
  let b : ℝ := (5 * ((g - (i + 1) : ℕ) : ℝ) - 5) / 2
  have ha : 0 ≤ a := by
    dsimp [a]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hb : 0 ≤ b := by
    have h : (1 : ℝ) ≤ (g - (i + 1) : ℕ) := by
      exact_mod_cast (show 1 ≤ g - (i + 1) by omega)
    dsimp [b]; linarith
  have hab : a + b + 1 = (5 * (g : ℝ) - 8) / 2 := by
    have h : (((i + 1) + (g - (i + 1)) : ℕ) : ℝ) = (g : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le (show i + 1 ≤ g by omega))
    push_cast at h
    dsimp [a, b]
    push_cast
    linarith
  refine ⟨U * V, mul_pos hU hV, ?_⟩
  intro n
  have hcoef : realCoeff (WP.RandomGeometry.primitiveSeparatingTerm P g i) n * xCritical ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (realCoeff (iteratedDeriv 1 (Phi P (i + 1))) k * xCritical ^ k) *
        (realCoeff (iteratedDeriv 1 (Phi P (g - (i + 1)))) (n - k) * xCritical ^ (n - k)) := by
    rw [primitive_separating_term_coefficient, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    have hp : xCritical ^ n = xCritical ^ k * xCritical ^ (n - k) := by
      rw [← pow_add, show k + (n - k) = n by omega]
    rw [hp]
    ring
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (realCoeff (iteratedDeriv 1 (Phi P (i + 1))) k * xCritical ^ k) *
      (realCoeff (iteratedDeriv 1 (Phi P (g - (i + 1)))) (n - k) * xCritical ^ (n - k))) ≤
      (n + 1 : ℕ) * (U * V * Real.rpow ((n : ℝ) + 1) (a + b)) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (n + 1), U * V * Real.rpow ((n : ℝ) + 1) (a + b) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
        have hup : realCoeff (iteratedDeriv 1 (Phi P (i + 1))) k * xCritical ^ k ≤
            U * Real.rpow ((n : ℝ) + 1) a := by
          apply (hu k).trans
          apply mul_le_mul_of_nonneg_left _ hU.le
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hkn 1) ha
        have hvp : realCoeff (iteratedDeriv 1 (Phi P (g - (i + 1)))) (n - k) *
            xCritical ^ (n - k) ≤ V * Real.rpow ((n : ℝ) + 1) b := by
          apply (hv (n - k)).trans
          apply mul_le_mul_of_nonneg_left _ hV.le
          exact Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n k) 1) hb
        have hnonneg : 0 ≤ realCoeff (iteratedDeriv 1 (Phi P (g - (i + 1)))) (n - k) *
            xCritical ^ (n - k) := by
          rw [marked_one_realCoeff_volume]
          have hp := diagonal_volume_pos_nonempty P (g - (i + 1)) (n - k + 1) (by omega)
            (by unfold Stable; omega)
          exact mul_nonneg (div_nonneg hp.le (by positivity))
            (pow_nonneg Analysis.xCritical_pos_parameter.le _)
        calc
          _ ≤ (U * Real.rpow ((n : ℝ) + 1) a) * (V * Real.rpow ((n : ℝ) + 1) b) :=
            mul_le_mul hup hvp hnonneg (mul_nonneg hU.le (Real.rpow_nonneg (by positivity) _))
          _ = _ := by
            have h := Real.rpow_add (by positivity : 0 < (n : ℝ) + 1) a b
            change Real.rpow ((n : ℝ) + 1) (a + b) =
              Real.rpow ((n : ℝ) + 1) a * Real.rpow ((n : ℝ) + 1) b at h
            rw [h]
            ring
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hcoef]
  apply hsum.trans_eq
  have h : Real.rpow ((n : ℝ) + 1) (a + b + 1) =
      Real.rpow ((n : ℝ) + 1) (a + b) * ((n : ℝ) + 1) :=
    (Real.rpow_add (by positivity : 0 < (n : ℝ) + 1) (a + b) 1).trans
      (congrArg (fun t : ℝ => Real.rpow ((n : ℝ) + 1) (a + b) * t) (Real.rpow_one _))
  rw [← hab, h]
  push_cast
  ring

end WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
