import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedGenusAllAllocationMajorant
import Papers.WP.Proof.RandomGeometry.PrimitiveCoefficientRatio

/-! ONE coefficient-ratio constant for ALL g>=2 once n is large.
The genuine uniform local-limit ratio supplies the large-genus branch;
only finitely many remaining fixed genera use their proved Manin--Zograf
bounds. No compact density restriction or genus-uniform prior is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows

theorem all_positive_genus_cusp_coefficient_ratio (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - k) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤ C * xCritical ^ (k - 1) := by
  classical
  obtain ⟨H, _hH, hlarge⟩ := primitive_coefficient_ratio P
  let K := Nat.ceil (H + 1) + 2
  have hK : H + 1 ≤ (K : ℝ) := by
    have hh := Nat.le_ceil (H + 1)
    dsimp [K]
    push_cast
    linarith
  choose C hC N hN hsmall using (fun i : Fin K =>
    fixed_genus_all_cusp_coefficient_ratio P G (max 2 i.val) (by omega))
  let D := 3 + ∑ i : Fin K, C i
  let M := max (K + 1) (∑ i : Fin K, N i)
  have hsum : 0 ≤ ∑ i : Fin K, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  have hD : 0 < D := by dsimp [D]; linarith
  have h3 : 3 ≤ D := by dsimp [D]; linarith
  refine ⟨D, hD, M, by dsimp [M, K]; omega, ?_⟩
  intro g hg n hn k hk hkn
  have hnK : K + 1 ≤ n := (le_max_left _ _).trans hn
  have hnR : H ≤ ((n - 1 : ℕ) : ℝ) := by
    have hKN : (K : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ n - 1 by omega)
    linarith
  by_cases hgK : K ≤ g
  · have hgR : (K : ℝ) ≤ g := by exact_mod_cast hgK
    have hsize : H ≤ min (2 * (g : ℝ) - 1) ((n - 1 : ℕ) : ℝ) :=
      le_min (by linarith) hnR
    obtain ⟨hx, _hp, hr⟩ := hlarge g n (by omega) hsize
    have hh := hr (k - 1) (by omega)
    rw [show n - 1 - (k - 1) = n - k by omega] at hh
    exact hh.trans (mul_le_mul h3 (pow_le_pow_left₀ hx.1.le hx.2.le _)
      (pow_nonneg hx.1.le _) hD.le)
  · let i : Fin K := ⟨g, lt_of_not_ge hgK⟩
    have hiN : N i ≤ n := by
      have hs : N i ≤ ∑ j : Fin K, N j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)
      exact hs.trans ((le_max_right _ _).trans hn)
    have hiC : C i ≤ D := by
      have hs : C i ≤ ∑ j : Fin K, C j :=
        Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
      dsimp [D]
      linarith
    have hh := hsmall i n hiN k hk hkn
    have he : max 2 i.val = g := by dsimp [i]; omega
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hiC
      (pow_nonneg Analysis.xCritical_pos_parameter.le _))

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
