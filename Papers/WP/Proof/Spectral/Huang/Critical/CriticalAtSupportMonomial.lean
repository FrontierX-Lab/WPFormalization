import Papers.WP.Proof.External.Classical.HuangActualExpansion
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Monomial
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialCoefficientLinear
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.PositiveSupportLength

/-! The critical monomial expansion at the supplied positive support length. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP WP.External Real Filter Polynomial CriticalCountProof PositiveBudgets
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

set_option maxHeartbeats 1500000 in
-- The support ceiling is estimated directly, including when L is below one.
theorem critical_monomial_at_length {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc)
    (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered) (b : HuangBump) (M L B : ℝ)
    (hM : 0 < M) (hL : 0 < L) (hB : 0 ≤ B)
    (htest : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ D : ℕ, 2 ≤ D ∧
      ∀ᶠ g : ℕ in atTop, ∀ n q j : ℕ, 2 ≤ q → 1 ≤ j → j < q →
        (n + 1 : ℝ) ≤ M * sqrt g → (L + 2) * q ≤ (g : ℝ) ^ θ →
        huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n (q - 2)
          (huangConvolutionTest b j) ((j : ℝ) * L) ≤
          ((D * q : ℕ) : ℝ) ^ (D * q) / (g : ℝ) ^ (q - 1) * (n + 1 : ℝ) ^ q := by
  obtain ⟨θ, hθ, C, hC, hevent⟩ := critical_actual_orbital_remainder G H A Bsrc Wsrc Dsrc M hM
  obtain ⟨D, hD⟩ := exists_nat_gt
    (max ((C * (⌈L⌉₊ + 1) + 2 : ℕ) : ℝ) (max (exp (3 * L)) B))
  have hD0 : C * (⌈L⌉₊ + 1) + 2 ≤ D := by
    exact_mod_cast (le_max_left _ _).trans hD.le
  have hExp : exp (3 * L) ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD.le)
  have hBD : B ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD.le)
  refine ⟨θ, hθ, D, by omega, ?_⟩
  filter_upwards [hevent] with g hg
  intro n q j hq hj hjq hn hqg
  let ρ := huangOrder (q - 2) ((j : ℝ) * L)
  have hρq : ρ ≤ (⌈L⌉₊ + 1) * q := by
    have hceil : ⌈(j : ℝ) * L⌉₊ ≤ j * ⌈L⌉₊ := by
      apply Nat.ceil_le.mpr
      exact_mod_cast mul_le_mul_of_nonneg_left (Nat.le_ceil L) (Nat.cast_nonneg j)
    unfold ρ huangOrder
    have hjm := Nat.mul_le_mul_right ⌈L⌉₊ hjq.le
    have hqminus : q - 2 + 2 = q := by omega
    nlinarith
  have hρg : (ρ : ℝ) ≤ (g : ℝ) ^ θ := by
    apply (show (ρ : ℝ) ≤ ((⌈L⌉₊ + 1) * q : ℕ) by exact_mod_cast hρq).trans
    apply le_trans _ hqg
    push_cast
    have hh := (Nat.ceil_lt_add_one (by linarith : 0 ≤ L)).le
    nlinarith
  have hh := hg n (q - 2) (huangConvolutionTest b j) ((j : ℝ) * L) B (htest j hj) hn hρg
  have hp := monomial_prefactor_bound C D q j ρ L B (by omega) (by omega) hρq hD0 hExp hBD hB
  have hr1 : q - 2 + 1 = q - 1 := by omega
  have hr2 : q - 2 + 2 = q := by omega
  rw [hr1, hr2] at hh
  calc
    _ ≤ _ := hh
    _ = (((C * ρ : ℕ) : ℝ) ^ (C * ρ) * exp (3 * ((j : ℝ) * L)) * B) /
        (g : ℝ) ^ (q - 1) * (n + 1 : ℝ) ^ q := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1500000 in
-- Reindex the original coefficient maps before dividing by the genus.
/-- The J.37 error on the full critical window at this cutoff. -/
theorem critical_monomial_at_support {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Set.Icc (-L) L) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℕ, ∃ E : OriginalOrbitalExpansion G H (huangCanonicalCoefficients G H A) C,
    ∃ Z : ℝ, 0 ≤ Z ∧ ∃ ht : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) Z,
    ∃ θ : ℝ, 0 < θ ∧ ∃ K : ℕ, 2 ≤ K ∧
      ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, (n + 1 : ℝ) ≤ M * sqrt g →
        let ω := polynomialCoefficientLinear G H A (huangCanonicalCoefficients G H A)
          C n E b L Z ht
        ∀ q j : ℕ, 2 ≤ q → 1 ≤ j → j < q → (L + 2) * q ≤ (g : ℝ) ^ θ →
          |huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X ^ j))
            ((j : ℝ) * L) / (g : ℝ) -
            ∑ i ∈ Finset.Icc 1 (q - 1), ω i (Polynomial.X ^ j) / (g : ℝ) ^ i| ≤
              ((K * q : ℕ) : ℝ) ^ (K * q) / (g : ℝ) ^ q * (n + 1 : ℝ) ^ q := by
  obtain ⟨C, _, E⟩ := WP.V5.Spectral.Classical.actual_source_orbital_expansion G H A B W D
  obtain ⟨Z, hZ, ht⟩ := convolution_bounds_at_length b L hL hsupp
  obtain ⟨θ, hθ, K, hK, hMono⟩ := critical_monomial_at_length G H A B W D b M L Z hM hL hZ ht
  refine ⟨C, E, Z, hZ, ht, θ, hθ, K, hK, ?_⟩
  filter_upwards [hMono, eventually_ge_atTop 3] with g hMo hg
  intro n hn ω q j hq hj hjq hqg
  have hG : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  let p : Polynomial ℝ := Polynomial.X ^ j
  have hsplit : (∑ i ∈ Finset.Icc 1 (q - 1), ω i p / (g : ℝ) ^ i) =
      (∑ i ∈ Finset.Icc 1 (q - 1), ω i p / (g : ℝ) ^ (i - 1)) / (g : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hi₁ := (Finset.mem_Icc.mp hi).1
    rw [div_div, ← pow_succ, Nat.sub_add_cancel hi₁]
  have hp : huangPolynomialTest b p = huangConvolutionTest b j := polynomialTest_X_pow b j
  have hseries := polynomial_coefficient_series G H A _ C n E b L Z
    ht p (q - 2) (g : ℝ)
  change (∑ i ∈ Finset.Icc 1 (q - 2 + 1), ω i p / (g : ℝ) ^ (i - 1)) = _ at hseries
  rw [show q - 2 + 1 = q - 1 by omega, hp] at hseries
  change |huangOrbitalExpectation G H g n (huangPolynomialTest b p)
    ((j : ℝ) * L) / (g : ℝ) -
    ∑ i ∈ Finset.Icc 1 (q - 1), ω i p / (g : ℝ) ^ i| ≤ _
  rw [hsplit, hseries, hp, ← sub_div, abs_div, abs_of_pos hG]
  have he : huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n (q - 2)
      (huangConvolutionTest b j) ((j : ℝ) * L) =
    |huangOrbitalExpectation G H g n (huangConvolutionTest b j) ((j : ℝ) * L) -
      (huangLeadingOrbital (huangConvolutionTest b j) + ∑ i ∈ Finset.Icc 1 (q - 2),
        huangCanonicalCoefficients G H A i n (huangConvolutionTest b j) / (g : ℝ) ^ i)| := by
    unfold huangOrbitalRemainder
    congr 1
    ring
  rw [← he]
  refine (div_le_div_of_nonneg_right (hMo n q j hq hj hjq hn hqg) hG.le).trans_eq ?_
  have hpow : (g : ℝ) ^ q = (g : ℝ) ^ (q - 1) * g := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [hpow]
  field_simp [hG.ne']

end WP.V5.Spectral.NormalSourceMean
