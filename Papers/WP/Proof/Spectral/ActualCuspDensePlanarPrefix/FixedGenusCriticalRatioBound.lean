import Papers.WP.Proof.Coefficients.V5FixedGenusTails.Numerical
import Mathlib.Analysis.Normed.Group.Bounded

/-! A FIXED positive-genus ratio bound uniform in the ENTIRE remaining
coefficient index. This consumes the proved fixed-genus power law, rather
than assuming an ALL-k WP ratio or a genus-uniform endpoint estimate. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.FixedGenusTails

lemma fixed_genus_critical_coefficients_two_sided (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) :
    ∃ U b : ℝ, 0 < U ∧ 0 < b ∧
      (∀ m : ℕ, realCoeff (iteratedDeriv 1 (Phi P g)) m * xCritical ^ m ≤
        U * Real.rpow ((m : ℝ) + 1) ((5 * (g : ℝ) - 5) / 2)) ∧
      ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        b * Real.rpow ((j : ℝ) + 1) ((5 * (g : ℝ) - 5) / 2) ≤
          realCoeff (iteratedDeriv 1 (Phi P g)) j * xCritical ^ j := by
  obtain ⟨B, hB, hlim⟩ := numerical_all_markings_common_constant P G g
  let a := (5 * (g : ℝ) - 5) / 2
  let q (m : ℕ) := realCoeff (iteratedDeriv 1 (Phi P g)) m * xCritical ^ m /
    Real.rpow ((m : ℝ) + 1) a
  have ht : Tendsto q atTop (𝓝 (B / xCritical)) := by
    convert hlim 1 using 1
    · funext m
      dsimp [q, a]
      congr 1
      ring
    · simp only [pow_one]
  have hb : 0 < B / xCritical := div_pos hB Analysis.xCritical_pos_parameter
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto q ht).exists_norm_le
  let U := max 1 M
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hupper (m : ℕ) : realCoeff (iteratedDeriv 1 (Phi P g)) m * xCritical ^ m ≤
      U * Real.rpow ((m : ℝ) + 1) a := by
    have hm : q m ≤ U := (le_abs_self (q m)).trans
      ((hM (q m) (mem_range_self m)).trans (le_max_right _ _))
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < (m : ℝ) + 1) a)).mp hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.eventually (lt_mem_nhds (show (B / xCritical) / 2 < B / xCritical by linarith)))
  refine ⟨U, (B / xCritical) / 2, hU, by positivity, hupper, N, ?_⟩
  intro j hj
  exact ((lt_div_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < (j : ℝ) + 1) a)).mp
    (hN j hj)).le

theorem fixed_positive_genus_all_index_critical_ratio (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 1 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ m : ℕ, m ≤ j →
      (realCoeff (iteratedDeriv 1 (Phi P g)) m * xCritical ^ m) /
        (realCoeff (iteratedDeriv 1 (Phi P g)) j * xCritical ^ j) ≤ C := by
  obtain ⟨U, b, hU, hb, hu, N, hl⟩ := fixed_genus_critical_coefficients_two_sided P G g
  refine ⟨U / b, div_pos hU hb, N, ?_⟩
  intro j hj m hm
  let a := (5 * (g : ℝ) - 5) / 2
  have ha : 0 ≤ a := by
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
    dsimp [a]
    linarith
  have hpow : Real.rpow ((m : ℝ) + 1) a ≤ Real.rpow ((j : ℝ) + 1) a :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hm) ha
  have hp : 0 < Real.rpow ((j : ℝ) + 1) a := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) j * xCritical ^ j :=
    (mul_pos hb hp).trans_le (hl j hj)
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ U * Real.rpow ((m : ℝ) + 1) a := hu m
    _ ≤ U * Real.rpow ((j : ℝ) + 1) a := mul_le_mul_of_nonneg_left hpow hU.le
    _ = (U / b) * (b * Real.rpow ((j : ℝ) + 1) a) := by field_simp
    _ ≤ (U / b) * (realCoeff (iteratedDeriv 1 (Phi P g)) j * xCritical ^ j) :=
      mul_le_mul_of_nonneg_left (hl j hj) (div_nonneg hU.le hb.le)

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
