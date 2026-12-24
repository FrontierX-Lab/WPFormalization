import Papers.WP.Proof.Spectral.ActualCuspDenseTorus.PositiveGenusComplexPlanarMean
import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.FixedNonseparatingVolume

/-! The actual genus-zero child/genus-one parent WP ratio through arbitrarily
many cusps. The negative genus-zero MZ exponent is retained, not discarded. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma torus_one_handle_coefficient_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (n : ℝ) * ((n : ℝ) + 1) * realCoeff (iteratedDeriv 1 (Phi P 0)) (n + 1) /
        realCoeff (iteratedDeriv 1 (Phi P 1)) (n - 1) ≤ C := by
  obtain ⟨U, _, hU, _, hu, _, _⟩ := fixed_genus_critical_coefficients_two_sided P G 0
  obtain ⟨_, b, _, hb, _, N, hl⟩ := fixed_genus_critical_coefficients_two_sided P G 1
  have hxc := Analysis.xCritical_pos_parameter
  let C₀ := 2 * U / b
  refine ⟨C₀ / xCritical ^ 2, by dsimp [C₀]; positivity, N + 2, by omega, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : 0 < (n : ℝ) := by linarith
  let X := realCoeff (iteratedDeriv 1 (Phi P 0)) (n + 1) * xCritical ^ (n + 1)
  let Y := realCoeff (iteratedDeriv 1 (Phi P 1)) (n - 1) * xCritical ^ (n - 1)
  have hY : 0 < Y := mul_pos (positive_genus_parent_coefficient_pos P G 1 n
    (by norm_num) hn1) (pow_pos Analysis.xCritical_pos_parameter _)
  have hX : 0 ≤ X := by
    have hv := diagonal_volume_pos_nonempty P 0 (n + 2) (by omega) (by unfold Stable; omega)
    dsimp only [X]
    rw [marked_one_realCoeff_volume]
    exact mul_nonneg (div_nonneg hv.le (by positivity))
      (pow_nonneg Analysis.xCritical_pos_parameter.le _)
  have hu' : X ≤ U * Real.rpow ((n : ℝ) + 2) (-(5 : ℝ) / 2) := by
    simpa only [X, Nat.cast_zero, Nat.cast_add, Nat.cast_one, mul_zero,
      zero_sub, add_assoc, one_add_one_eq_two] using hu (n + 1)
  have hl' : b ≤ Y := by
    have h := hl (n - 1) (by omega)
    norm_num only [Nat.cast_one, mul_one, sub_self, zero_div, Real.rpow_zero, mul_one] at h
    have hp : Real.rpow ((n - 1 : ℕ) + (1 : ℝ)) 0 = 1 := Real.rpow_zero _
    rw [hp, mul_one] at h
    exact h
  have hscale : Real.rpow ((n : ℝ) + 2) (-(5 : ℝ) / 2) ≤ Real.rpow (n : ℝ) (-2) := by
    calc
      _ ≤ Real.rpow (n : ℝ) (-(5 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hnp (by linarith) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hpower : (n : ℝ) ^ 2 * Real.rpow (n : ℝ) (-2) = 1 := by
    have hr : Real.rpow (n : ℝ) (-2) = (Real.rpow (n : ℝ) 2)⁻¹ :=
      Real.rpow_neg hnp.le 2
    have hr2 : Real.rpow (n : ℝ) 2 = (n : ℝ) ^ 2 := Real.rpow_two _
    rw [hr, hr2]
    field_simp
  have hw : (n : ℝ) * ((n : ℝ) + 1) * X ≤ C₀ * Y := by
    calc
      _ ≤ (2 * (n : ℝ) ^ 2) * (U * Real.rpow (n : ℝ) (-2)) :=
        mul_le_mul (by nlinarith) (hu'.trans (mul_le_mul_of_nonneg_left hscale hU.le))
          hX (by positivity)
      _ = 2 * U := by nlinarith [hpower]
      _ = C₀ * b := by dsimp [C₀]; field_simp
      _ ≤ C₀ * Y := mul_le_mul_of_nonneg_left hl' (by dsimp [C₀]; positivity)
  have hr := (div_le_iff₀ hY).mpr hw
  have hpowX : xCritical ^ (n + 1) = xCritical ^ (n - 1) * xCritical ^ 2 := by
    rw [←pow_add, show n - 1 + 2 = n + 1 by omega]
  have haP := (positive_genus_parent_coefficient_pos P G 1 n (by norm_num) hn1).ne'
  have hid : (n : ℝ) * ((n : ℝ) + 1) *
      realCoeff (iteratedDeriv 1 (Phi P 0)) (n + 1) /
        realCoeff (iteratedDeriv 1 (Phi P 1)) (n - 1) =
      ((n : ℝ) * ((n : ℝ) + 1) * X / Y) / xCritical ^ 2 := by
    dsimp [X, Y]
    rw [hpowX]
    field_simp [haP, Analysis.xCritical_pos_parameter.ne']
  rw [hid]
  exact div_le_div_of_nonneg_right hr (pow_nonneg Analysis.xCritical_pos_parameter.le _)

lemma torus_nonseparating_volume_coefficient_identity (P : PsiTheory)
    (n : ℕ) (hn : 1 ≤ n) :
    volumeModel P 0 (n + 2) / volumeModel P 1 n =
      (1 / (2 * Real.pi ^ 2)) * ((n : ℝ) * ((n : ℝ) + 1) *
        realCoeff (iteratedDeriv 1 (Phi P 0)) (n + 1) /
          realCoeff (iteratedDeriv 1 (Phi P 1)) (n - 1)) := by
  rw [marked_one_realCoeff_volume, marked_one_realCoeff_volume,
    Nat.sub_add_cancel hn, show n + 1 + 1 = n + 2 by omega]
  have hdim : dimension 1 n = dimension 0 (n + 2) + 1 := by unfold dimension; omega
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
  have hV := (diagonal_volume_pos_nonempty P 1 n hn (by unfold Stable; omega)).ne'
  have hp : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hV, hp, hnR, hnR1, hf]
  ring

theorem torus_nonseparating_volume_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      volumeModel P 0 (n + 2) / volumeModel P 1 n ≤ C := by
  obtain ⟨C, hC, N, hN, hb⟩ := torus_one_handle_coefficient_bound P G
  refine ⟨C / (2 * Real.pi ^ 2), by positivity, N, hN, ?_⟩
  intro n hn
  rw [torus_nonseparating_volume_coefficient_identity P n (hN.trans hn)]
  calc
    _ ≤ (1 / (2 * Real.pi ^ 2)) * C := mul_le_mul_of_nonneg_left (hb n hn) (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
