import Papers.WP.Proof.Spectral.Huang.CoefficientSource.SourceMomentEstimate
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.CoefficientNormMonotone
import Papers.WP.Proof.External.Classical.HuangActualExpansion
import Papers.WP.Proof.External.Classical.HuangActualCoefficientNorm

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientComposite
open WP WP.External CriticalCountProof Polynomial Finset

/-- The source coefficient composite with one coherent Proposition3.6 witness.
The actual inverse-limit family and actual N_* are retained. The proven norm
is slightly stronger than the source n≥1 scope: it includes n=0. All constants
are fixed before j,Q,n,p; no genus parameter or relation j/Q occurs in (b). -/
theorem source_coefficients_complete {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(b:HuangBump) :
    ∃L B:ℝ,1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀t:ℕ,1 ≤ t → HuangTest (huangConvolutionTest b t) ((t:ℝ)*L) B) ∧
      ∃C0 cf:ℕ,2 ≤ C0 ∧ 2 ≤ cf ∧ SourceGeometricMoments G H A b L cf ∧
      (∀(Q:ℕ)(p:Polynomial ℝ),(Polynomial.X*p).natDegree ≤ Q →
        (∑t∈Icc 1 Q,|(Polynomial.X*p).coeff t|) ≤ (7:ℝ)^Q*huangPolynomialNorm b p) ∧
      (∀(j Q n:ℕ)(p:Polynomial ℝ),2 ≤ j → 1 ≤ Q →
        (Polynomial.X*p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A (j-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
          (n+1:ℝ)^j*((C0*(Q+j):ℕ):ℝ)^((2*cf+4)*j)*huangPolynomialNorm b p) ∧
      (∀(j Q n:ℕ)(p:Polynomial ℝ),2 ≤ j → j ≤ 2*Q → 1 ≤ Q →
        (Polynomial.X*p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A (j-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
          (n+1:ℝ)^j*(((3*C0*Q:ℕ):ℝ)^(2*cf+4))^j*huangPolynomialNorm b p) := by
  obtain ⟨C0,cf0,hC,hcf0,hnorm0⟩ := ZeroCuspTransfer.actual_coefficient_norm_all_cusps G H A b
  obtain ⟨L,B,hL,hB,ha,ht,cf,hcf,hcf0cf,hmoment⟩ := source_geometric_moments_exists G H A b cf0
  have ha0 : 0 ≤ huangMultiplierA b := by linarith
  have hnorm := coefficient_norm_constant_enlarge G H A b C0 cf0 cf hC hcf0cf ha0 hnorm0
  refine ⟨L,B,hL,hB,ha,ht,C0,cf,hC,hcf,hmoment,?_,hnorm,?_⟩
  · intro Q p hp
    by_cases hQ:1 ≤ Q
    · have hs : ∀x,L < |x| → huangBumpConvolution b x=0 := by
        simpa only [huangConvolutionTest,ite_eq_right (show (1:ℕ) ≠ 0 by omega),
          Nat.sub_self,huangPositiveConvolutionPower,Nat.cast_one,one_mul]
          using (ht 1 le_rfl).2.2.2.2.2
      exact actual_monomial_coefficient_conversion b L (by linarith) hs
        (bump_convolution_integral_one b) Q hQ p hp
    · have hQ0:Q=0 := by omega
      subst Q
      simpa only [Icc_eq_empty_of_lt (by omega : (0:ℕ) < 1),sum_empty,pow_zero,one_mul]
        using (huangPolynomialBound_norm b p ha0).1
  · exact coefficient_AQ_specialization G H A b C0 cf ha0 hnorm

/-- The printed J.8 bounds on the original WP source. The single geometric-moment
constant applies also at zero cusps, and the coefficient bounds apply at positive cusps. -/
theorem source_coefficients_J8 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered) (b : HuangBump) :
    ∃ L B : ℝ, 1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀ t : ℕ, 1 ≤ t → HuangTest (huangConvolutionTest b t) ((t : ℝ) * L) B) ∧
      ∃ C₀ cf : ℕ, 2 ≤ C₀ ∧ 2 ≤ cf ∧ SourceGeometricMoments G H A b L cf ∧
      (∀ (Q : ℕ) (p : Polynomial ℝ), (Polynomial.X * p).natDegree ≤ Q →
        (∑ t ∈ Icc 1 Q, |(Polynomial.X * p).coeff t|) ≤ (7 : ℝ) ^ Q * huangPolynomialNorm b p) ∧
      (∀ (j Q n : ℕ) (p : Polynomial ℝ), 2 ≤ j → 1 ≤ Q → 1 ≤ n →
        (Polynomial.X * p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A (j - 1) n (huangPolynomialTest b (Polynomial.X * p))| ≤
          (n + 1 : ℝ) ^ j * ((C₀ * (Q + j) : ℕ) : ℝ) ^ ((2 * cf + 4) * j) *
            huangPolynomialNorm b p) ∧
      (∀ (j Q n : ℕ) (p : Polynomial ℝ), 2 ≤ j → j ≤ 2 * Q → 1 ≤ Q → 1 ≤ n →
        (Polynomial.X * p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A (j - 1) n (huangPolynomialTest b (Polynomial.X * p))| ≤
          (n + 1 : ℝ) ^ j * (((3 * C₀ * Q : ℕ) : ℝ) ^ (2 * cf + 4)) ^ j *
            huangPolynomialNorm b p) := by
  obtain ⟨C, hC, hexp⟩ := Classical.actual_source_orbital_expansion G H A Bsrc Wsrc Dsrc
  obtain ⟨C₀, D₀, hC₀, _, hnorm⟩ :=
    Classical.actual_source_coefficient_norm G H A Bsrc Wsrc Dsrc b
  obtain ⟨L, B, hL, hB, ha, htest⟩ := actual_bump_tests b
  obtain ⟨c, hc, hcC, hcK, hBc, hExp⟩ := exists_moment_constant C (⌈L⌉₊ + 2) L B
  let cf := max c D₀
  let base := max 2 C₀
  have hc' : c ≤ cf := le_max_left _ _
  have hD₀ : D₀ ≤ cf := le_max_right _ _
  have ha0 : 0 ≤ huangMultiplierA b := zero_le_one.trans ha.le
  have hmoment := source_moments_of_expansion G H A b L B C cf hC hL hB htest hexp
    (hcC.trans hc') (hcK.trans hc') (hBc.trans (by exact_mod_cast hc'))
    (hExp.trans (by exact_mod_cast hc'))
  have hbound (j Q n : ℕ) (p : Polynomial ℝ) (hj : 2 ≤ j) (hQ : 1 ≤ Q) (hn : 1 ≤ n)
      (hp : (Polynomial.X * p).natDegree ≤ Q) :
      |huangCanonicalCoefficients G H A (j - 1) n (huangPolynomialTest b (Polynomial.X * p))| ≤
        (n + 1 : ℝ) ^ j * ((base * (Q + j) : ℕ) : ℝ) ^ ((2 * cf + 4) * j) *
          huangPolynomialNorm b p := by
    have hPos : 0 < C₀ * (Q + j) := Nat.mul_pos (by omega) (by omega)
    have h1 : (1 : ℝ) ≤ ((C₀ * (Q + j) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hPos
    have hBase : ((C₀ * (Q + j) : ℕ) : ℝ) ≤ ((base * (Q + j) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right (Q + j) (le_max_right 2 C₀)
    have hExponent : D₀ * j ≤ (2 * cf + 4) * j := Nat.mul_le_mul_right j (by omega)
    have hpow := (pow_le_pow_right₀ h1 hExponent).trans
      (pow_le_pow_left₀ (zero_le_one.trans h1) hBase ((2 * cf + 4) * j))
    exact (hnorm j Q n p hj hQ hn hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (huangPolynomialBound_norm b p ha0).1)
  refine ⟨L, B, hL, hB, ha, htest, base, cf, le_max_left _ _, hc.trans hc',
    hmoment, ?_, hbound, ?_⟩
  · intro Q p hp
    by_cases hQ : 1 ≤ Q
    · have hs : ∀ x, L < |x| → huangBumpConvolution b x = 0 := by
        simpa only [huangConvolutionTest, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
          Nat.sub_self, huangPositiveConvolutionPower, Nat.cast_one, one_mul]
          using (htest 1 le_rfl).2.2.2.2.2
      exact actual_monomial_coefficient_conversion b L (zero_lt_one.trans_le hL) hs
        (bump_convolution_integral_one b) Q hQ p hp
    · have hQ0 : Q = 0 := by omega
      subst Q
      simpa only [Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), sum_empty, pow_zero, one_mul]
        using (huangPolynomialBound_norm b p ha0).1
  · intro j Q n p hj hjQ hQ hn hp
    have hBase : ((base * (Q + j) : ℕ) : ℝ) ≤ ((3 * base * Q : ℕ) : ℝ) := by
      exact_mod_cast (show base * (Q + j) ≤ 3 * base * Q by nlinarith)
    have hpow := pow_le_pow_left₀ (by positivity) hBase ((2 * cf + 4) * j)
    have h := (hbound j Q n p hj hQ hn hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (huangPolynomialBound_norm b p ha0).1)
    simpa only [pow_mul] using h

end WP.V5.Spectral.CoefficientComposite
