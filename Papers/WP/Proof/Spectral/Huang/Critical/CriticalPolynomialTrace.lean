import Papers.WP.Proof.Spectral.Huang.Critical.CriticalMonomialBounds
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialTerminal
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialDegreeDomain

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External Real Filter Polynomial
open scoped Topology

/-- The actual critical polynomial trace estimate. L,C₀,D₀ are fixed before
the cusp-envelope M is chosen. The test is the literal H_(X*p) built from the
fixed double bump, and its first two coefficients are the SAME actual Ω,κ.

This estimate holds uniformly for every degree 2≤Q≤g^σ, hence applies to
growing powers and logarithmic degrees without substituting a moving cusp
parameter into a fixed-density limit theorem. -/
theorem critical_actual_polynomial_trace {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H) (b : HuangBump) :
    ∃ L : ℝ, ∃ C₀ D₀ : ℕ, 1 ≤ L ∧ 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
      ∀ M : ℝ, 0 < M → ∃ σ : ℝ, 0 < σ ∧ 3 * σ * D₀ < 1 / 2 ∧
        ∀ᶠ g : ℕ in atTop, ∀ (n Q : ℕ) (p : Polynomial ℝ) (Z : ℝ),
          1 ≤ n → 2 ≤ Q → (Q : ℝ) ≤ (g : ℝ) ^ σ →
          (n + 1 : ℝ) ≤ M * sqrt g → (Polynomial.X * p).natDegree ≤ Q →
          HuangPolynomialBound b p Z →
          huangPolynomialRemainder G H A b g n Q p L ≤
            (2 * (n + 1 : ℝ) ^ 3 * ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ 3) /
              (g : ℝ) ^ 2 + (n + 1 : ℝ) ^ 2 / (g : ℝ) * (1 / 2 : ℝ) ^ Q) * Z := by
  obtain ⟨L, B, hL, hB, _ha, htest, C₀, D₀, hC₀, hD₀, htransfer⟩ :=
    huang_classical_polynomial_transfer G H A b
  refine ⟨L, C₀, D₀, hL, hC₀, hD₀, ?_⟩
  intro M hM
  obtain ⟨θ, hθ, D, hD, hmonomial⟩ :=
    critical_actual_monomial_error G H A b M L B hM hL hB htest
  let C := max (3 * C₀) D₀
  obtain ⟨σ, hσ, hsmall⟩ := exists_between (show (0 : ℝ) <
    min θ (min (1 / (16 * ((D : ℝ) + 1))) (1 / (8 * ((C : ℝ) + 1)))) by positivity)
  have hσθ : σ < θ := (lt_min_iff.mp hsmall).1
  have hσD : 4 * σ * D < 1 / 2 := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * ((D : ℝ) + 1))).mp
      (lt_min_iff.mp (lt_min_iff.mp hsmall).2).1
    nlinarith
  have hσC : σ * C < 1 / 8 := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((C : ℝ) + 1))).mp
      (lt_min_iff.mp (lt_min_iff.mp hsmall).2).2
    nlinarith
  have hσD₀ : 3 * σ * D₀ < 1 / 2 := by
    have hd : (D₀ : ℝ) ≤ C := by exact_mod_cast (show D₀ ≤ C from le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hd hσ.le]
  refine ⟨σ, hσ, hσD₀, ?_⟩
  have hterminal := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    (critical_polynomial_terminal M σ D hM hσ hσD)
  filter_upwards [hmonomial, hterminal,
    critical_degree_support_domain L θ σ hL hσθ,
    critical_canonical_coefficient_ratio M σ C₀ D₀ hM hC₀ hD₀ (by dsimp [C] at hσC; linarith),
    eventually_ge_atTop 3] with g hmono hterm hsupport hratio hg
  intro n Q p Z hn hQ hQg hnM hdeg hnorm
  let q := Q + 2
  let E : ℝ := ((D * q : ℕ) : ℝ) ^ (D * q) / (g : ℝ) ^ q * (n + 1 : ℝ) ^ q
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hmonobound : ∀ j : ℕ, 1 ≤ j → j ≤ Q →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
        (huangConvolutionTest b j) ((j : ℝ) * L) ≤ (g : ℝ) * E := by
    intro j hj hjQ
    have hh := hmono n q j (by dsimp [q]; omega) hj (by dsimp [q]; omega) hnM (hsupport Q hQ hQg)
    have hqR : q - 2 = Q := by dsimp [q]; omega
    rw [hqR] at hh
    apply hh.trans_eq
    have hp : (g : ℝ) ^ q = (g : ℝ) ^ (q - 1) * g := by
      have he : q - 1 + 1 = q := by dsimp [q]
      simpa only [he] using (pow_succ (g : ℝ) (q - 1))
    dsimp [E]
    rw [hp]
    field_simp [hg0.ne']
  have hraw := htransfer g n Q p Z E hg hn (by omega) hdeg hnorm hE
    (hratio n Q (by omega) hnM hQg) hmonobound
  have ht := hterm Q hQ hQg (n + 1) (by positivity) hnM
  have herr : (7 : ℝ) ^ Q * (g : ℝ) * E ≤
      (n + 1 : ℝ) ^ 2 / (g : ℝ) * (1 / 2 : ℝ) ^ Q := by
    calc
      _ = ((n + 1 : ℝ) ^ 2 / (g : ℝ)) *
          ((7 : ℝ) ^ Q * ((D * (Q + 2) : ℕ) : ℝ) ^ (D * (Q + 2)) *
            ((n + 1 : ℝ) / (g : ℝ)) ^ Q) := by
        dsimp [E, q]
        rw [pow_add, pow_add, div_pow]
        field_simp [hg0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  exact hraw.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) hnorm.1)

end WP.V5.Spectral
