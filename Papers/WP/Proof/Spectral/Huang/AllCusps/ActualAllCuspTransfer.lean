import Papers.WP.Proof.Spectral.Huang.AllCusps.AllCuspPolynomialTransfer
import Papers.WP.Proof.Spectral.Huang.AllCusps.ScaledMonomialDictionary
import Papers.WP.Proof.Spectral.Huang.AllCusps.ActualAllCuspCoefficientNorm
import Papers.WP.Proof.External.Classical.HuangActualExpansion

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ZeroCuspTransfer
open WP.External CriticalCountProof Polynomial Finset Real

/-- The same native actual transfer type, now including n=0, with the literal
limit-defined κ and an explicitly source-normalized D0=2cf+4. -/
theorem actual_polynomial_transfer_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ L B : ℝ, 1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) ∧
      ∃ C0 cf : ℕ, 2 ≤ C0 ∧ 2 ≤ cf ∧
        let D0 := 2*cf+4;
        ∀ (g n Q : ℕ) (p : Polynomial ℝ) (Z E : ℝ),3 ≤ g → 1 ≤ Q →
          (Polynomial.X*p).natDegree ≤ Q → HuangPolynomialBound b p Z → 0 ≤ E →
          ((n+1:ℝ)*(((3*C0*Q:ℕ):ℝ)^D0)/(g:ℝ) ≤ 1/2) →
          (∀ j : ℕ,1 ≤ j → j ≤ Q →
            huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
              (huangConvolutionTest b j) ((j:ℝ)*L) ≤ (g:ℝ)*E) →
          huangPolynomialRemainder G H A b g n Q p L ≤
            (2*(n+1:ℝ)^3*((((3*C0*Q:ℕ):ℝ)^D0)^3)/(g:ℝ)^2+(7:ℝ)^Q*(g:ℝ)*E)*Z :=
  polynomial_transfer_for_original_all_cusps G H A (actualLimitCoefficients G H)
    (originalExpansionConstant G H A) (actualLimitCoefficients_original_expansion G H A) b

/-- The WHOLE source finite polynomial-transfer statement, with no positive-n
restriction and no extra E≥0 premise. Source omega indices and g^-1 scaling
are explicit, including the leading functional as omega1. -/
theorem source_polynomial_transfer_all_cusps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ L B : ℝ,1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) ∧
      ∃ C0 cf : ℕ,2 ≤ C0 ∧ 2 ≤ cf ∧
        let D0 := 2*cf+4;
        ∀ (g n Q : ℕ) (p : Polynomial ℝ) (E : ℝ),3 ≤ g → 1 ≤ Q →
          (Polynomial.X*p).natDegree ≤ Q →
          ((n+1:ℝ)*(((3*C0*Q:ℕ):ℝ)^D0)/(g:ℝ) ≤ 1/2) →
          (∀ j : ℕ,1 ≤ j → j ≤ Q →
            |huangOrbitalExpectation G H g n (huangConvolutionTest b j) ((j:ℝ)*L)/(g:ℝ)-
              ∑ i∈Icc 1 (Q+1),omegaCoefficient (huangCanonicalCoefficients G H A) n
                (huangConvolutionTest b j) i/(g:ℝ)^i| ≤ E) →
          huangPolynomialRemainder G H A b g n Q p L ≤
            (2*(n+1:ℝ)^3*((((3*C0*Q:ℕ):ℝ)^D0)^3)/(g:ℝ)^2+
              (7:ℝ)^Q*(g:ℝ)*E)*huangPolynomialNorm b p := by
  obtain ⟨L,B,hL,hB,ha,ht,C0,cf,hC,hcf,hmain⟩ := actual_polynomial_transfer_all_cusps G H A b
  refine ⟨L,B,hL,hB,ha,ht,C0,cf,hC,hcf,?_⟩
  dsimp only
  intro g n Q p E hg hQ hp hratio hmon
  have hgp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hE : 0 ≤ E := (abs_nonneg _).trans (hmon 1 (by omega) hQ)
  have hraw (j : ℕ) (hj : 1 ≤ j) (hjQ : j ≤ Q) :
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
        (huangConvolutionTest b j) ((j:ℝ)*L) ≤ (g:ℝ)*E := by
    have h := hmon j hj hjQ
    have he := scaled_error_eq_raw_div G H (huangCanonicalCoefficients G H A) g n Q (by omega)
      (convolutionTestInSpace b L B ht j) ((j:ℝ)*L)
    change |huangOrbitalExpectation G H g n (huangConvolutionTest b j) ((j:ℝ)*L)/(g:ℝ)-
      ∑ i∈Icc 1 (Q+1),omegaCoefficient (huangCanonicalCoefficients G H A) n
        (huangConvolutionTest b j) i/(g:ℝ)^i|=
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
        (huangConvolutionTest b j) ((j:ℝ)*L)/(g:ℝ) at he
    rw [he] at h
    exact ((div_le_iff₀ hgp).mp h).trans_eq (mul_comm _ _)
  exact hmain g n Q p (huangPolynomialNorm b p) E hg hQ hp
    (huangPolynomialBound_norm b p (by linarith)) hE hratio hraw

/-- The printed J.10 transfer, including zero cusps, on the common marked and
bordered WP source. Fixed-order cusp polynomiality supplies the interpolation data. -/
theorem source_polynomial_transfer_J10_of_classical_polynomiality {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered)
    (hpoly : SourceCuspPolynomiality G H A Bsrc Wsrc Dsrc) (b : HuangBump) :
    ∃ L B : ℝ, 1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B) ∧
      ∃ C₀ cf : ℕ, 2 ≤ C₀ ∧ 2 ≤ cf ∧
        let D₀ := 2 * cf + 4
        ∀ (g n Q : ℕ) (p : Polynomial ℝ) (E : ℝ), 3 ≤ g → 1 ≤ Q →
          (Polynomial.X * p).natDegree ≤ Q →
          ((n + 1 : ℝ) * ((3 * C₀ * Q : ℕ) : ℝ) ^ D₀ / (g : ℝ) ≤ 1 / 2) →
          (∀ j : ℕ, 1 ≤ j → j ≤ Q →
            |huangOrbitalExpectation G H g n (huangConvolutionTest b j) ((j : ℝ) * L) / (g : ℝ) -
              ∑ i ∈ Icc 1 (Q + 1), omegaCoefficient (huangCanonicalCoefficients G H A) n
                (huangConvolutionTest b j) i / (g : ℝ) ^ i| ≤ E) →
          huangPolynomialRemainder G H A b g n Q p L ≤
            (2 * (n + 1 : ℝ) ^ 3 * (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ 3 / (g : ℝ) ^ 2 +
              (7 : ℝ) ^ Q * (g : ℝ) * E) * huangPolynomialNorm b p := by
  obtain ⟨L, B, hL, hB, ha, htests⟩ := actual_bump_tests b
  obtain ⟨C, _, hExp⟩ := Classical.actual_source_orbital_expansion G H A Bsrc Wsrc Dsrc
  obtain ⟨C₀, cf, hC₀, hcf, hNorm⟩ :=
    actual_coefficient_norm_all_cusps_of_source_polynomiality G H A Bsrc Wsrc Dsrc hpoly b
  let D₀ := 2 * cf + 4
  refine ⟨L, B, hL, hB, ha, htests, C₀, cf, hC₀, hcf, ?_⟩
  dsimp only
  intro g n Q p E hg hQ hp hratio hmon
  let κ := huangCanonicalCoefficients G H A
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hE : 0 ≤ E := (abs_nonneg _).trans (hmon 1 le_rfl hQ)
  have hZ := (huangPolynomialBound_norm b p (zero_le_one.trans ha.le)).1
  have hsupp : ∀ x, L < |x| → huangBumpConvolution b x = 0 := by
    simpa only [huangConvolutionTest, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
      Nat.sub_self, huangPositiveConvolutionPower, Nat.cast_one, one_mul]
      using (htests 1 le_rfl).2.2.2.2.2
  have hcoeff := actual_monomial_coefficient_conversion b L (zero_lt_one.trans_le hL) hsupp
    (bump_convolution_integral_one b) Q hQ p hp
  have hraw (j : ℕ) (hj : 1 ≤ j) (hjQ : j ≤ Q) :
      huangOrbitalRemainder G H κ g n Q (huangConvolutionTest b j) ((j : ℝ) * L) ≤ (g : ℝ) * E := by
    have h := hmon j hj hjQ
    have he := scaled_error_eq_raw_div G H κ g n Q (by omega)
      (convolutionTestInSpace b L B htests j) ((j : ℝ) * L)
    change |huangOrbitalExpectation G H g n (huangConvolutionTest b j) ((j : ℝ) * L) / (g : ℝ) -
      ∑ i ∈ Icc 1 (Q + 1), omegaCoefficient κ n (huangConvolutionTest b j) i / (g : ℝ) ^ i| =
      huangOrbitalRemainder G H κ g n Q (huangConvolutionTest b j) ((j : ℝ) * L) / (g : ℝ) at he
    change |huangOrbitalExpectation G H g n (huangConvolutionTest b j) ((j : ℝ) * L) / (g : ℝ) -
      ∑ i ∈ Icc 1 (Q + 1), omegaCoefficient κ n (huangConvolutionTest b j) i / (g : ℝ) ^ i| ≤ E at h
    rw [he] at h
    exact ((div_le_iff₀ hg0).mp h).trans_eq (mul_comm _ _)
  have hTransfer := PolynomialTransferProof.source_polynomial_transfer
    (polynomialOrbitalLinear G H A g n hg b L B htests)
    (polynomialCoefficientLinear G H A κ C n hExp b L B htests)
    g n Q C₀ D₀ p (huangPolynomialNorm b p) E hg hQ hZ hE hp hratio hcoeff
    (by
      intro i hi
      have hi₂ : 2 ≤ i := by have := (mem_Icc.mp hi).1; omega
      rw [polynomialCoefficientLinear_apply G H A κ C n hExp b L B htests i hi₂]
      exact hNorm i Q n p hi₂ hQ hp)
    (by
      intro j hj
      exact actual_polynomial_monomial_error G H A κ C g n Q hExp hg b L B
        (zero_le_one.trans hL) hB htests E j (hraw j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
  rw [polynomialOrbitalLinear_common_cutoff G H A g n hg b L B
      (zero_le_one.trans hL) hB htests (Polynomial.X * p) Q hp,
    polynomialCoefficientLinear_one,
    polynomialCoefficientLinear_apply G H A κ C n hExp b L B htests 2 le_rfl] at hTransfer
  exact hTransfer

end WP.V5.Spectral.ZeroCuspTransfer
