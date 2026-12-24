import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedGenusAllAllocationMajorant
import Papers.WP.Proof.RandomGeometry.PrimitiveNonseparatingVolumeRatio

/-! Fixed positive-genus one-handle coefficients are genuinely bounded
through arbitrarily many cusps. The Manin--Zograf powers are consumed with
their actual two-index shift, not with a genus-uniform prior. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma fixed_genus_one_handle_coefficient_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 2 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (n : ℝ) * ((n : ℝ) + 1) * realCoeff (iteratedDeriv 1 (Phi P (g - 1))) (n + 1) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤ C := by
  obtain ⟨U, _, hU, _, hu, _, _⟩ := fixed_genus_critical_coefficients_two_sided P G (g - 1)
  obtain ⟨_, b, _, hb, _, N, hl⟩ := fixed_genus_critical_coefficients_two_sided P G g
  let a : ℝ := (5 * ((g - 1 : ℕ) : ℝ) - 5) / 2
  let A : ℝ := (5 * (g : ℝ) - 5) / 2
  have ha : 0 ≤ a := by
    have hgr : (1 : ℝ) ≤ (g - 1 : ℕ) := by exact_mod_cast (show 1 ≤ g - 1 by omega)
    dsimp [a]; linarith
  have hgap : a + 2 ≤ A := by
    dsimp [a, A]
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    linarith
  have hxc := Analysis.xCritical_pos_parameter
  have h3 : 0 < Real.rpow (3 : ℝ) a := Real.rpow_pos_of_pos (by norm_num) a
  let C₀ := (2 * U * Real.rpow (3 : ℝ) a) / b
  refine ⟨C₀ / xCritical ^ 2, by dsimp [C₀]; positivity, N + 2, by omega, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : 0 < (n : ℝ) := by linarith
  let X := realCoeff (iteratedDeriv 1 (Phi P (g - 1))) (n + 1) * xCritical ^ (n + 1)
  let Y := realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) * xCritical ^ (n - 1)
  have hY : 0 < Y := mul_pos (positive_genus_parent_coefficient_pos P G g n (by omega) hn1)
    (pow_pos Analysis.xCritical_pos_parameter _)
  have hX : 0 ≤ X := by
    have hv := diagonal_volume_pos_nonempty P (g - 1) (n + 1 + 1) (by omega)
      (by unfold Stable; omega)
    dsimp only [X]
    rw [marked_one_realCoeff_volume]
    exact mul_nonneg (div_nonneg hv.le (by positivity))
      (pow_nonneg Analysis.xCritical_pos_parameter.le _)
  have hu' : X ≤ U * Real.rpow ((n : ℝ) + 2) a := by
    simpa only [X, a, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hu (n + 1)
  have hl' : b * Real.rpow (n : ℝ) A ≤ Y := by
    have h := hl (n - 1) (by omega)
    simpa only [Y, A, Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel] using h
  have hscale : Real.rpow ((n : ℝ) + 2) a ≤ Real.rpow (3 : ℝ) a * Real.rpow (n : ℝ) a := by
    calc
      _ ≤ Real.rpow (3 * (n : ℝ)) a := Real.rpow_le_rpow (by positivity) (by linarith) ha
      _ = _ := Real.mul_rpow (by norm_num) hnp.le
  have hpow : Real.rpow (n : ℝ) (a + 2) ≤ Real.rpow (n : ℝ) A :=
    Real.rpow_le_rpow_of_exponent_le hnR hgap
  have hadd : Real.rpow (n : ℝ) (a + 2) = Real.rpow (n : ℝ) a * (n : ℝ) ^ 2 :=
    (Real.rpow_add hnp a 2).trans
      (congrArg (fun t : ℝ => Real.rpow (n : ℝ) a * t) (Real.rpow_two _))
  have hw : (n : ℝ) * ((n : ℝ) + 1) * X ≤ C₀ * Y := by
    calc
      _ ≤ (2 * (n : ℝ) ^ 2) * (U * (Real.rpow (3 : ℝ) a * Real.rpow (n : ℝ) a)) :=
        mul_le_mul (by nlinarith) (hu'.trans (mul_le_mul_of_nonneg_left hscale hU.le))
          hX (by positivity)
      _ = (2 * U * Real.rpow (3 : ℝ) a) * Real.rpow (n : ℝ) (a + 2) := by
        rw [hadd]
        ring
      _ ≤ (2 * U * Real.rpow (3 : ℝ) a) * Real.rpow (n : ℝ) A :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C₀ * (b * Real.rpow (n : ℝ) A) := by dsimp [C₀]; field_simp
      _ ≤ C₀ * Y := mul_le_mul_of_nonneg_left hl' (by dsimp [C₀]; positivity)
  have hr := (div_le_iff₀ hY).mpr hw
  have hpowX : xCritical ^ (n + 1) = xCritical ^ (n - 1) * xCritical ^ 2 := by
    rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
  have haP := (positive_genus_parent_coefficient_pos P G g n (by omega) hn1).ne'
  have hid : (n : ℝ) * ((n : ℝ) + 1) *
      realCoeff (iteratedDeriv 1 (Phi P (g - 1))) (n + 1) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) =
      ((n : ℝ) * ((n : ℝ) + 1) * X / Y) / xCritical ^ 2 := by
    dsimp [X, Y]
    rw [hpowX]
    field_simp [haP, Analysis.xCritical_pos_parameter.ne']
  rw [hid]
  exact div_le_div_of_nonneg_right hr (pow_nonneg Analysis.xCritical_pos_parameter.le _)

end WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
