import Papers.WP.Proof.Spectral.Huang.AllCusps.AllCuspCoefficientNorm

noncomputable section
universe u v w
namespace WP.V5.Spectral.ZeroCuspTransfer
open WP.External CriticalCountProof Finset Polynomial

lemma coefficient_majorant_all_cusps {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (κ : HuangCoefficients) (C : ℕ)
    (h : OriginalOrbitalExpansion G H κ C) (b : HuangBump) (L B : ℝ)
    (ht : ∀j:ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (C₀ D₀ : ℕ)
    (hnorm : ∀ (i Q n : ℕ) (p : Polynomial ℝ),2 ≤ i → 1 ≤ Q →
      (Polynomial.X*p).natDegree ≤ Q →
      |originalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
        (n+1:ℝ)^i*(((C₀*(Q+i):ℕ):ℝ)^(D₀*i))*huangPolynomialNorm b p)
    (n Q i : ℕ) (p : Polynomial ℝ) (Z : ℝ)
    (hi : 2 ≤ i) (hQ : 1 ≤ Q) (hdeg : (Polynomial.X*p).natDegree ≤ Q)
    (ha : 0 ≤ huangMultiplierA b) (hZ : HuangPolynomialBound b p Z) :
    |polynomialCoefficientLinear G H A κ C n h b L B ht i (Polynomial.X*p)| ≤
      (n+1:ℝ)^i*(((C₀*(Q+i):ℕ):ℝ)^(D₀*i))*Z := by
  rw [polynomialCoefficientLinear_apply G H A κ C n h b L B ht i hi]
  have he := original_coefficient_unique G H A κ (originalCoefficients G H A)
    C (originalExpansionConstant G H A) n h (originalExpansionConstant_spec G H A).2
    (i-1) (by omega) (polynomialTestInSpace b L B ht (Polynomial.X*p))
  rw [polynomialTestInSpace_coe] at he
  rw [he]
  exact (hnorm i Q n p hi hQ hdeg).trans
    (mul_le_mul_of_nonneg_left (huangPolynomialNorm_le b p Z ha hZ) (by positivity))

theorem polynomial_transfer_for_original_all_cusps {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (κ : HuangCoefficients) (C : ℕ)
    (h : OriginalOrbitalExpansion G H κ C) (b : HuangBump) :
    ∃ L B : ℝ,1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀j:ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) ∧
      ∃ C₀ cf : ℕ,2 ≤ C₀ ∧ 2 ≤ cf ∧
        let D₀ := 2*cf+4;
        ∀(g n Q:ℕ)(p:Polynomial ℝ)(Z E:ℝ),3 ≤ g → 1 ≤ Q →
          (Polynomial.X*p).natDegree ≤ Q → HuangPolynomialBound b p Z → 0 ≤ E →
          ((n+1:ℝ)*(((3*C₀*Q:ℕ):ℝ)^D₀)/(g:ℝ) ≤ 1/2) →
          (∀j:ℕ,1 ≤ j → j ≤ Q →
            huangOrbitalRemainder G H κ g n Q (huangConvolutionTest b j) ((j:ℝ)*L) ≤ (g:ℝ)*E) →
          polynomialRemainderFor G H κ b g n Q p L ≤
            (2*(n+1:ℝ)^3*((((3*C₀*Q:ℕ):ℝ)^D₀)^3)/(g:ℝ)^2+
              (7:ℝ)^Q*(g:ℝ)*E)*Z := by
  obtain ⟨L,B,hL,hB,ha,ht⟩ := actual_bump_tests b
  obtain ⟨C₀,cf,hC₀,hcf,hnorm⟩ := original_coefficient_norm_all_cusps G H A b
  let D₀ := 2*cf+4
  refine ⟨L,B,hL,hB,ha,ht,C₀,cf,hC₀,hcf,?_⟩
  dsimp only
  intro g n Q p Z E hg hQ hdeg hZ hE hratio herr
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
      exact coefficient_majorant_all_cusps G H A κ C h b L B ht C₀ D₀ hnorm
        n Q i p Z (by have := (mem_Icc.mp hi).1; omega) hQ hdeg ha0 hZ)
    (by
      intro j hj
      exact actual_polynomial_monomial_error G H A κ C g n Q h hg b L B hL0 hB ht E j
        (herr j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
  rw [polynomialOrbitalLinear_common_cutoff G H A g n hg b L B hL0 hB ht (Polynomial.X*p) Q hdeg,
    polynomialCoefficientLinear_one,
    polynomialCoefficientLinear_apply G H A κ C n h b L B ht 2 (by omega)] at hh
  exact hh

end WP.V5.Spectral.ZeroCuspTransfer
