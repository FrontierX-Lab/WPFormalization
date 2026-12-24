import Papers.WP.Proof.Spectral.Huang.Sublinear.ActualOrbital
import Papers.WP.Proof.Spectral.Huang.Sublinear.PolynomialDomain
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalMonomialBounds
import Papers.WP.Proof.Spectral.Huang.Detector.HuangPolynomialData
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

universe u v w

namespace WP.V5.Spectral.NormalSourceMean
open WP WP.External Real Filter Polynomial

/-- The polynomial orbital estimate (S.14) for growing degrees in the
sublinear cusp range, with the fixed source multiplier and coefficients. -/
theorem sublinear_actual_polynomial_trace_fixed_data {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered)
    (b : HuangBump) (d : HuangPolynomialData G H A b) :
    ∃ σ : ℝ, 0 < σ ∧ 3 * σ * d.degreeExponent < 1 ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ᶠ τ : ℝ in atTop, ∀ (g n Q : ℕ) (p : Polynomial ℝ),
        τ = (g : ℝ) / (n + 1 : ℝ) → n₀ ≤ n → 2 ≤ Q → (Q : ℝ) ≤ τ ^ σ →
        (Polynomial.X * p).natDegree ≤ Q →
        huangPolynomialRemainder G H A b g n Q p d.length ≤
          (2 * (n + 1 : ℝ) ^ 3 * ((((3 * d.coefficientBase * Q : ℕ) : ℝ) ^ d.degreeExponent) ^ 3) /
            (g : ℝ) ^ 2 + (n + 1 : ℝ) ^ 2 / (g : ℝ) * (1 / 2 : ℝ) ^ Q) * huangPolynomialNorm b p := by
  obtain ⟨C, n₀, hC, hn₀, horb⟩ := sublinear_actual_orbital_remainder G H A Bsrc Wsrc Dsrc
  let L := d.length
  let B := d.bound
  let C₀ := d.coefficientBase
  let D₀ := d.degreeExponent
  let J := C * (⌈L⌉₊ + 1)
  obtain ⟨D, hD⟩ := exists_nat_gt (max ((J + 2 : ℕ) : ℝ) (max (exp (3 * L)) B))
  have hD0 : J + 2 ≤ D := by exact_mod_cast (le_max_left _ _).trans hD.le
  have hExp : exp (3 * L) ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD.le)
  have hBD : B ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD.le)
  obtain ⟨σ, hσ, hσlim⟩ := exists_between (show (0 : ℝ) < 1 / (8 * ((max C (max D D₀) : ℕ) + 1 : ℝ)) by positivity)
  have hlim : 8 * σ * ((max C (max D D₀) : ℕ) + 1 : ℝ) < 1 := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((max C (max D D₀) : ℕ) + 1 : ℝ))).mp hσlim
    linarith
  have hσC : 2 * σ * C ≤ 1 := by
    have hh : (C : ℝ) ≤ (max C (max D D₀) : ℕ) := by exact_mod_cast le_max_left C (max D D₀)
    nlinarith
  have hσD₀ : 3 * σ * D₀ < 1 := by
    have hh : (D₀ : ℝ) ≤ (max C (max D D₀) : ℕ) := by
      exact_mod_cast (le_max_right D D₀).trans (le_max_right C _)
    nlinarith
  have hσD : 4 * σ * D < 1 := by
    have hh : (D : ℝ) ≤ (max C (max D D₀) : ℕ) := by
      exact_mod_cast (le_max_left D D₀).trans (le_max_right C _)
    nlinarith
  refine ⟨σ, hσ, hσD₀, n₀, hn₀, ?_⟩
  filter_upwards [sublinear_polynomial_power_budget J σ C (by positivity) hσ hσC,
    sublinear_polynomial_power_budget (6 * C₀) σ D₀ (by positivity) hσ (by nlinarith),
    sublinear_polynomial_terminal σ D hσ hσD, eventually_ge_atTop (3 : ℝ)]
    with τ horbpow hcoeffpow hterminal hτ
  intro g n Q p hτeq hn hQ hdeg hp
  have hn1 : 1 ≤ n := by omega
  have hs : (0 : ℝ) < n + 1 := by positivity
  have hg : 3 ≤ g := by
    have hh := (le_div_iff₀ hs).mp (hτeq ▸ hτ)
    exact_mod_cast (show (3 : ℝ) ≤ g by nlinarith [show (0 : ℝ) ≤ n by positivity])
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  let q := Q + 2
  let E : ℝ := ((D * q : ℕ) : ℝ) ^ (D * q) / (g : ℝ) ^ q * (n + 1 : ℝ) ^ q
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hmonobound : ∀ j : ℕ, 1 ≤ j → j ≤ Q →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
        (huangConvolutionTest b j) ((j : ℝ) * L) ≤ (g : ℝ) * E := by
    intro j hj hjQ
    let ρ := huangOrder Q ((j : ℝ) * L)
    have hrq : q - 2 = Q := by dsimp [q]; omega
    have hρq : ρ ≤ (⌈L⌉₊ + 1) * q := by
      simpa only [hrq, ρ] using convolution_support_order L d.length_ge_one q j (by dsimp [q]; omega) (by dsimp [q]; omega)
    have hb : ((C * ρ : ℕ) : ℝ) ≤ (J : ℝ) * (Q + 2 : ℝ) := by
      dsimp only [J]
      exact_mod_cast (show C * ρ ≤ (C * (⌈L⌉₊ + 1)) * (Q + 2) by
        rw [mul_assoc]; exact Nat.mul_le_mul_left C hρq)
    have hdom : ((C * ρ : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ g := by
      apply (le_div_iff₀ hs).mp
      rw [← hτeq]
      exact (pow_le_pow_left₀ (by positivity) hb _).trans (horbpow Q hQ hdeg)
    have hh := horb g n Q (huangConvolutionTest b j) ((j : ℝ) * L) B
      (d.convolution_tests j hj) hn hdom
    have hprefix := monomial_prefactor_bound C D q j ρ L B (by dsimp [q]; omega)
      (by dsimp [q]; omega) hρq hD0 hExp hBD d.bound_nonneg
    calc
      _ ≤ _ := hh
      _ = (((C * ρ : ℕ) : ℝ) ^ (C * ρ) * exp (3 * ((j : ℝ) * L)) * B) /
          (g : ℝ) ^ (Q + 1) * (n + 1 : ℝ) ^ q := by dsimp only [ρ, q]; ring
      _ ≤ (((D * q : ℕ) : ℝ) ^ (D * q)) /
          (g : ℝ) ^ (Q + 1) * (n + 1 : ℝ) ^ q := by gcongr
      _ = _ := by dsimp only [E, q]; rw [show Q + 2 = (Q + 1) + 1 by omega, pow_succ (g : ℝ) (Q + 1)]; field_simp [hg0.ne']
  have hcoeffbase : ((3 * C₀ * Q : ℕ) : ℝ) * 2 ≤ (6 * (C₀ : ℝ)) * (Q + 2 : ℝ) := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ C₀ by positivity]
  have hcoeff : ((n + 1 : ℝ) * (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) / (g : ℝ)) ≤ 1 / 2 := by
    have h₁ : (2 : ℝ) ≤ 2 ^ D₀ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) d.degreeExponent_pos
    have hh : (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) * 2 ≤ τ := by
      calc
        _ ≤ (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) * 2 ^ D₀ := by gcongr
        _ = ((((3 * C₀ * Q : ℕ) : ℝ) * 2) ^ D₀) := (mul_pow _ _ _).symm
        _ ≤ _ := (pow_le_pow_left₀ (by positivity) hcoeffbase _).trans (hcoeffpow Q hQ hdeg)
    have hbound := (le_div_iff₀ hs).mp (hτeq ▸ hh)
    apply (div_le_iff₀ hg0).mpr
    linarith
  have hnorm := huangPolynomialBound_norm b p (by linarith [d.multiplier_gt_one] : 0 ≤ huangMultiplierA b)
  have hraw := d.transfer g n Q p (huangPolynomialNorm b p) E hg hn1 (by omega) hp hnorm hE hcoeff hmonobound
  have hterminal' : (7 : ℝ) ^ Q * (g : ℝ) * E ≤
      (n + 1 : ℝ) ^ 2 / (g : ℝ) * (1 / 2 : ℝ) ^ Q := by
    have he : 1 / τ = (n + 1 : ℝ) / (g : ℝ) := by rw [hτeq, one_div_div]
    calc
      _ = ((n + 1 : ℝ) ^ 2 / (g : ℝ)) *
          ((7 : ℝ) ^ Q * ((D * (Q + 2) : ℕ) : ℝ) ^ (D * (Q + 2)) * (1 / τ) ^ Q) := by
        dsimp only [E, q]
        rw [he, pow_add, pow_add, div_pow]
        field_simp [hg0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hterminal Q hQ hdeg) (by positivity)
  exact hraw.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hterminal') hnorm.1)

/-- Proposition S.8 constructs the common multiplier data from the original
source. The same data works at the power degree and at every fixed positive
logarithmic degree. -/
theorem sublinear_actual_polynomial_trace {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered) (b : HuangBump) :
    ∃ d : HuangPolynomialData G H A b,
      let estimate := fun (n₀ : ℕ) (degree : ℝ → ℕ) =>
        ∀ᶠ τ : ℝ in atTop, ∀ (g n : ℕ) (p : Polynomial ℝ),
          τ = (g : ℝ) / (n + 1 : ℝ) → n₀ ≤ n → (Polynomial.X * p).natDegree ≤ degree τ →
          huangPolynomialRemainder G H A b g n (degree τ) p d.length ≤
            (2 * (n + 1 : ℝ) ^ 3 *
              ((((3 * d.coefficientBase * degree τ : ℕ) : ℝ) ^ d.degreeExponent) ^ 3) /
                (g : ℝ) ^ 2 + (n + 1 : ℝ) ^ 2 / (g : ℝ) * (1 / 2 : ℝ) ^ degree τ) *
              huangPolynomialNorm b p
      ∃ σ : ℝ, ∃ n₀ : ℕ, 0 < σ ∧ 3 * σ * d.degreeExponent < 1 ∧ 2 ≤ n₀ ∧
        estimate n₀ (fun τ => ⌊τ ^ σ⌋₊) ∧
        ∀ K : ℝ, 0 < K → estimate n₀ (fun τ => ⌈K * log τ⌉₊) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A Bsrc Wsrc Dsrc b
  obtain ⟨σ, hσ, hsmall, n₀, hn₀, hestimate⟩ := sublinear_actual_polynomial_trace_fixed_data
    G H A Bsrc Wsrc Dsrc b d
  refine ⟨d, σ, n₀, hσ, hsmall, hn₀, ?_, ?_⟩
  · filter_upwards [hestimate, sublinear_power_degree_envelope σ hσ] with τ hτ hQ
    intro g n p hgen hn hp
    exact hτ g n ⌊τ ^ σ⌋₊ p hgen hn hQ.1 hQ.2 hp
  · intro K hK
    filter_upwards [hestimate, sublinear_log_degree_envelope K σ hK hσ] with τ hτ hQ
    intro g n p hgen hn hp
    exact hτ g n ⌈K * log τ⌉₊ p hgen hn hQ.1 hQ.2 hp

end WP.V5.Spectral.NormalSourceMean
