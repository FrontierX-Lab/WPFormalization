import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.FixedSeparatingConvolution
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentSeries

/-! Every fixed-genus positive-genus separating volume term is bounded
uniformly over all sufficiently many cusps. The whole finite genus sum
then remains bounded; both cusp-allocation endpoints have been retained. -/
noncomputable section
set_option autoImplicit false
universe u v
open scoped BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma fixed_genus_separating_coefficient_ratio_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g i : ℕ) (hg : 2 ≤ g) (hi : i < g - 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      realCoeff (WP.RandomGeometry.primitiveSeparatingTerm P g i) n /
        realCoeff (Phi P g) n ≤ C := by
  obtain ⟨U, hU, hu⟩ := fixed_genus_separating_term_weighted_upper P G g i hg hi
  obtain ⟨_, b, _, hb, _, N, hl⟩ := fixed_genus_critical_coefficients_two_sided P G g
  let e := (5 * (g : ℝ) - 8) / 2
  let A := (5 * (g : ℝ) - 5) / 2
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hgap : e + 1 ≤ A := by dsimp [e, A]; linarith
  have h2 : 0 < Real.rpow (2 : ℝ) e := Real.rpow_pos_of_pos (by norm_num) e
  have hxc := Analysis.xCritical_pos_parameter
  let C₀ := (U * Real.rpow (2 : ℝ) e) / b
  refine ⟨C₀ / xCritical, by dsimp [C₀]; positivity, N + 2, by omega, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : 0 < (n : ℝ) := by linarith
  let W := realCoeff (WP.RandomGeometry.primitiveSeparatingTerm P g i) n * xCritical ^ n
  let Y := realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) * xCritical ^ (n - 1)
  have hY : 0 < Y := mul_pos (positive_genus_parent_coefficient_pos P G g n (by omega) hn1)
    (pow_pos hxc _)
  have hl' : b * Real.rpow (n : ℝ) A ≤ Y := by
    have h := hl (n - 1) (by omega)
    simpa only [Y, A, Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel] using h
  have hscale : Real.rpow ((n : ℝ) + 1) e ≤ Real.rpow (2 : ℝ) e * Real.rpow (n : ℝ) e := by
    calc
      _ ≤ Real.rpow (2 * (n : ℝ)) e := Real.rpow_le_rpow (by positivity) (by linarith) he
      _ = _ := Real.mul_rpow (by norm_num) hnp.le
  have hadd : Real.rpow (n : ℝ) (e + 1) = Real.rpow (n : ℝ) e * (n : ℝ) :=
    (Real.rpow_add hnp e 1).trans
      (congrArg (fun t : ℝ => Real.rpow (n : ℝ) e * t) (Real.rpow_one _))
  have hw : (n : ℝ) * W ≤ C₀ * Y := by
    calc
      _ ≤ (n : ℝ) * (U * Real.rpow ((n : ℝ) + 1) e) :=
        mul_le_mul_of_nonneg_left (hu n) hnp.le
      _ ≤ (n : ℝ) * (U * (Real.rpow (2 : ℝ) e * Real.rpow (n : ℝ) e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hU.le) hnp.le
      _ = (U * Real.rpow (2 : ℝ) e) * Real.rpow (n : ℝ) (e + 1) := by rw [hadd]; ring
      _ ≤ (U * Real.rpow (2 : ℝ) e) * Real.rpow (n : ℝ) A :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hgap) (mul_pos hU h2).le
      _ = C₀ * (b * Real.rpow (n : ℝ) A) := by dsimp [C₀]; field_simp
      _ ≤ C₀ * Y := mul_le_mul_of_nonneg_left hl' (by dsimp [C₀]; positivity)
  have hr := (div_le_iff₀ hY).mpr hw
  have hlink := WP.V5.DenseM2.realCoeff_iterated_succ P g 0 (n - 1)
  simp only [zero_add, iteratedDeriv_zero, Nat.sub_add_cancel hn1,
    Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel] at hlink
  have hPhi : realCoeff (Phi P g) n ≠ 0 := by
    rw [TightSeparating.unmarked_realCoeff_volume]
    exact (div_pos (diagonal_volume_pos_nonempty P g n hn1 (by unfold Stable; omega))
      (by positivity)).ne'
  have hp : xCritical ^ n = xCritical ^ (n - 1) * xCritical := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  have hid : realCoeff (WP.RandomGeometry.primitiveSeparatingTerm P g i) n /
      realCoeff (Phi P g) n = ((n : ℝ) * W / Y) / xCritical := by
    dsimp only [W, Y]
    rw [hlink, hp]
    field_simp [hPhi, hnp.ne', hxc.ne']
  rw [hid]
  exact div_le_div_of_nonneg_right hr hxc.le

theorem fixed_genus_separating_volume_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 2 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      primitiveSeparatingVolumeSum P g n ≤ C := by
  classical
  have hterm : ∀ i : Fin (g - 1), ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      realCoeff (WP.RandomGeometry.primitiveSeparatingTerm P g i.val) n /
        realCoeff (Phi P g) n ≤ C :=
    fun i => fixed_genus_separating_coefficient_ratio_bound P G g i.val hg i.isLt
  choose Cs hCs Ns hNs hb using hterm
  let C := 1 + ∑ i : Fin (g - 1), Cs i
  let N := 1 + ∑ i : Fin (g - 1), Ns i
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => (hCs i).le))
  refine ⟨C / (2 * Real.pi ^ 2), by positivity, N, by dsimp [N]; omega, ?_⟩
  intro n hn
  rw [primitive_separating_volume_coefficient_identity P g n hg]
  have hsum : (∑ i ∈ Finset.range (g - 1),
      realCoeff (WP.RandomGeometry.primitiveSeparatingTerm P g i) n /
        realCoeff (Phi P g) n) ≤ C := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i n (by
      have hi : Ns i ≤ ∑ i : Fin (g - 1), Ns i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp [N] at hn; omega))
    exact hs.trans (by dsimp [C]; linarith)
  calc
    _ ≤ (1 / (2 * Real.pi ^ 2)) * C := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
