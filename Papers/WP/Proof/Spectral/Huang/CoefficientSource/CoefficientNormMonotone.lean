import Papers.WP.Proof.Spectral.Huang.AllCusps.ActualAllCuspCoefficientNorm

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientComposite
open WP WP.External CriticalCountProof Polynomial

theorem coefficient_norm_constant_enlarge {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(b:HuangBump)(C0 cf0 cf:ℕ)
    (hC:2 ≤ C0)(hcf:cf0 ≤ cf)(ha:0 ≤ huangMultiplierA b)
    (hnorm:∀(i Q n:ℕ)(p:Polynomial ℝ),2 ≤ i → 1 ≤ Q →
      (Polynomial.X*p).natDegree ≤ Q →
      |huangCanonicalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
        (n+1:ℝ)^i*((C0*(Q+i):ℕ):ℝ)^((2*cf0+4)*i)*huangPolynomialNorm b p) :
    ∀(i Q n:ℕ)(p:Polynomial ℝ),2 ≤ i → 1 ≤ Q →
      (Polynomial.X*p).natDegree ≤ Q →
      |huangCanonicalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
        (n+1:ℝ)^i*((C0*(Q+i):ℕ):ℝ)^((2*cf+4)*i)*huangPolynomialNorm b p := by
  intro i Q n p hi hQ hp
  have hbase : (1:ℝ) ≤ ((C0*(Q+i):ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ C0*(Q+i) by nlinarith)
  have he : (2*cf0+4)*i ≤ (2*cf+4)*i := Nat.mul_le_mul_right i (by omega)
  have hpow := pow_le_pow_right₀ hbase he
  have hn := (huangPolynomialBound_norm b p ha).1
  exact (hnorm i Q n p hi hQ hp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hn)

/-- Exact A_Q specialization, retaining j≤2Q and D0=2cf+4. -/
theorem coefficient_AQ_specialization {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)(b:HuangBump)(C0 cf:ℕ)(ha:0 ≤ huangMultiplierA b)
    (hnorm:∀(i Q n:ℕ)(p:Polynomial ℝ),2 ≤ i → 1 ≤ Q →
      (Polynomial.X*p).natDegree ≤ Q →
      |huangCanonicalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
        (n+1:ℝ)^i*((C0*(Q+i):ℕ):ℝ)^((2*cf+4)*i)*huangPolynomialNorm b p) :
    ∀(i Q n:ℕ)(p:Polynomial ℝ),2 ≤ i → i ≤ 2*Q → 1 ≤ Q →
      (Polynomial.X*p).natDegree ≤ Q →
      |huangCanonicalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
        (n+1:ℝ)^i*(((3*C0*Q:ℕ):ℝ)^(2*cf+4))^i*huangPolynomialNorm b p := by
  intro i Q n p hi hiQ hQ hp
  have hbase : ((C0*(Q+i):ℕ):ℝ) ≤ ((3*C0*Q:ℕ):ℝ) := by
    exact_mod_cast (show C0*(Q+i) ≤ 3*C0*Q by nlinarith)
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ((C0*(Q+i):ℕ):ℝ)) hbase ((2*cf+4)*i)
  have hh := (hnorm i Q n p hi hQ hp).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
      (huangPolynomialBound_norm b p ha).1)
  simpa only [pow_mul] using hh

end WP.V5.Spectral.CoefficientComposite
