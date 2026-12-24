import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialCoefficientLinear
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualLimitCoefficients
import Papers.WP.Proof.Spectral.Huang.Polynomial.BumpDictionary
import Papers.WP.Proof.Spectral.Huang.Classical.HuangCoefficientNormExternal
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests
import Papers.WP.Proof.Spectral.Huang.Polynomial.ScalarTransfer

noncomputable section
universe u v w
namespace WP.V5.Spectral.CriticalCountProof
open WP.External Finset Polynomial

/-- The exact polynomial remainder, with the coefficient family made explicit.
The actual same-G expectation and the common QL cutoff are unchanged. -/
def polynomialRemainderFor {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (κ : HuangCoefficients)
    (b : HuangBump) (g n Q : ℕ) (p : Polynomial ℝ) (L : ℝ) : ℝ :=
  let f := huangPolynomialTest b (Polynomial.X*p)
  |huangOrbitalExpectation G H g n f ((Q:ℝ)*L)-huangLeadingOrbital f-κ 1 n f/(g:ℝ)|

lemma coefficient_majorant_for_original {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (κ : HuangCoefficients) (C : ℕ)
    (h : OriginalOrbitalExpansion G H κ C) (b : HuangBump) (L B : ℝ)
    (ht : ∀j:ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (C₀ D₀ : ℕ)
    (hnorm : ∀ (i Q n : ℕ) (p : Polynomial ℝ),2 ≤ i → 1 ≤ Q → 1 ≤ n →
      (Polynomial.X*p).natDegree ≤ Q →
      |originalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
        (n+1:ℝ)^i*(((C₀*(Q+i):ℕ):ℝ)^(D₀*i))*huangPolynomialNorm b p)
    (n Q i : ℕ) (p : Polynomial ℝ) (Z : ℝ)
    (hi : 2 ≤ i) (hQ : 1 ≤ Q) (hn : 1 ≤ n) (hdeg : (Polynomial.X*p).natDegree ≤ Q)
    (ha : 0 ≤ huangMultiplierA b) (hZ : HuangPolynomialBound b p Z) :
    |polynomialCoefficientLinear G H A κ C n h b L B ht i (Polynomial.X*p)| ≤
      (n+1:ℝ)^i*(((C₀*(Q+i):ℕ):ℝ)^(D₀*i))*Z := by
  rw [polynomialCoefficientLinear_apply G H A κ C n h b L B ht i hi]
  have he := original_coefficient_unique G H A κ (originalCoefficients G H A)
    C (originalExpansionConstant G H A) n h (originalExpansionConstant_spec G H A).2
    (i-1) (by omega) (polynomialTestInSpace b L B ht (Polynomial.X*p))
  rw [polynomialTestInSpace_coe] at he
  rw [he]
  exact (hnorm i Q n p hi hQ hn hdeg).trans
    (mul_le_mul_of_nonneg_left (huangPolynomialNorm_le b p Z ha hZ) (by positivity))

/-- Actual monomial errors use their own jL cutoff. Linearity uses the one
fixed functional, and cutoff independence identifies both without a new error. -/
lemma actual_polynomial_monomial_error {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (κ : HuangCoefficients) (C g n Q : ℕ)
    (h : OriginalOrbitalExpansion G H κ C) (hg : 3 ≤ g)
    (b : HuangBump) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (ht : ∀j:ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (E : ℝ) (j : ℕ)
    (hj : huangOrbitalRemainder G H κ g n Q (huangConvolutionTest b j) ((j:ℝ)*L) ≤ (g:ℝ)*E) :
    |polynomialOrbitalLinear G H A g n hg b L B ht (Polynomial.X^j)-
      ∑i∈Icc 1 (Q+1),polynomialCoefficientLinear G H A κ C n h b L B ht i (Polynomial.X^j)/(g:ℝ)^(i-1)| ≤
        (g:ℝ)*E := by
  rw [polynomialOrbitalLinear_common_cutoff G H A g n hg b L B hL hB ht (Polynomial.X^j) j (by simp)]
  rw [polynomial_coefficient_series,polynomialTest_X_pow]
  convert hj using 1
  unfold huangOrbitalRemainder
  congr 1
  ring

/-- Full deterministic source transfer for any coefficient family characterized
by the original additive-domain expansion. Every expectation, coefficient and
norm is literal; no polynomial transfer estimate is a hypothesis. -/
theorem polynomial_transfer_for_original {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (κ : HuangCoefficients) (C : ℕ)
    (h : OriginalOrbitalExpansion G H κ C) (b : HuangBump) :
    ∃ L B : ℝ,1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀j:ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) ∧
      ∃ C₀ D₀ : ℕ,1 ≤ C₀ ∧ 1 ≤ D₀ ∧
        ∀(g n Q:ℕ)(p:Polynomial ℝ)(Z E:ℝ),3 ≤ g → 1 ≤ n → 1 ≤ Q →
          (Polynomial.X*p).natDegree ≤ Q → HuangPolynomialBound b p Z → 0 ≤ E →
          ((n+1:ℝ)*(((3*C₀*Q:ℕ):ℝ)^D₀)/(g:ℝ) ≤ 1/2) →
          (∀j:ℕ,1 ≤ j → j ≤ Q →
            huangOrbitalRemainder G H κ g n Q (huangConvolutionTest b j) ((j:ℝ)*L) ≤ (g:ℝ)*E) →
          polynomialRemainderFor G H κ b g n Q p L ≤
            (2*(n+1:ℝ)^3*((((3*C₀*Q:ℕ):ℝ)^D₀)^3)/(g:ℝ)^2+
              (7:ℝ)^Q*(g:ℝ)*E)*Z := by
  obtain ⟨L,B,hL,hB,ha,ht⟩ := actual_bump_tests b
  obtain ⟨C₀,D₀,hC₀,hD₀,hnorm⟩ := original_coefficient_norm_exists G H A b
  refine ⟨L,B,hL,hB,ha,ht,C₀,D₀,hC₀,hD₀,?_⟩
  intro g n Q p Z E hg hn hQ hdeg hZ hE hratio herr
  have hL0 : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 1).trans hL
  have ha0 : 0 ≤ huangMultiplierA b := (by norm_num : (0:ℝ) ≤ 1).trans ha.le
  have hs : ∀x,L < |x| → huangBumpConvolution b x=0 := by
    simpa only [huangConvolutionTest,ite_eq_right (show (1:ℕ) ≠ 0 by omega),
      Nat.sub_self,huangPositiveConvolutionPower,Nat.cast_one,one_mul] using (ht 1 le_rfl).2.2.2.2.2
  have hcoeff : (∑j∈Icc 1 Q,|(Polynomial.X*p).coeff j|) ≤ 7^Q*Z := by
    exact (actual_monomial_coefficient_conversion b L (by linarith) hs
      (bump_convolution_integral_one b) Q hQ p hdeg).trans
      (mul_le_mul_of_nonneg_left (huangPolynomialNorm_le b p Z ha0 hZ) (by positivity))
  have hh := PolynomialTransferProof.source_polynomial_transfer
    (polynomialOrbitalLinear G H A g n hg b L B ht)
    (polynomialCoefficientLinear G H A κ C n h b L B ht)
    g n Q C₀ D₀ p Z E hg hQ hZ.1 hE hdeg hratio hcoeff
    (by
      intro i hi
      exact coefficient_majorant_for_original G H A κ C h b L B ht C₀ D₀ hnorm
        n Q i p Z (by have := (mem_Icc.mp hi).1; omega) hQ hn hdeg ha0 hZ)
    (by
      intro j hj
      exact actual_polynomial_monomial_error G H A κ C g n Q h hg b L B hL0 hB ht E j
        (herr j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
  rw [polynomialOrbitalLinear_common_cutoff G H A g n hg b L B hL0 hB ht (Polynomial.X*p) Q hdeg,
    polynomialCoefficientLinear_one,
    polynomialCoefficientLinear_apply G H A κ C n h b L B ht 2 (by omega)] at hh
  exact hh

/-- The actual limit-defined kappa gives the full source transfer, with no
old own-unabsorbed choice or aggregate polynomial admission in its ancestry. -/
theorem huang_polynomial_transfer_proved {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ L B : ℝ,1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀j:ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) ∧
      ∃ C₀ D₀ : ℕ,1 ≤ C₀ ∧ 1 ≤ D₀ ∧
        ∀(g n Q:ℕ)(p:Polynomial ℝ)(Z E:ℝ),3 ≤ g → 1 ≤ n → 1 ≤ Q →
          (Polynomial.X*p).natDegree ≤ Q → HuangPolynomialBound b p Z → 0 ≤ E →
          ((n+1:ℝ)*(((3*C₀*Q:ℕ):ℝ)^D₀)/(g:ℝ) ≤ 1/2) →
          (∀j:ℕ,1 ≤ j → j ≤ Q →
            huangOrbitalRemainder G H (actualLimitCoefficients G H) g n Q
              (huangConvolutionTest b j) ((j:ℝ)*L) ≤ (g:ℝ)*E) →
          polynomialRemainderFor G H (actualLimitCoefficients G H) b g n Q p L ≤
            (2*(n+1:ℝ)^3*((((3*C₀*Q:ℕ):ℝ)^D₀)^3)/(g:ℝ)^2+
              (7:ℝ)^Q*(g:ℝ)*E)*Z :=
  polynomial_transfer_for_original G H A (actualLimitCoefficients G H)
    (originalExpansionConstant G H A) (actualLimitCoefficients_original_expansion G H A) b

end WP.V5.Spectral.CriticalCountProof
