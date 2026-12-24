import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalBridge
import Papers.WP.Proof.Spectral.Huang.Classical.OriginalCuspPolynomialityClassical
import Papers.WP.Proof.Spectral.Huang.AllCusps.PositiveNodeExtrapolation
import Papers.WP.Proof.Spectral.Huang.AllCusps.ZeroCuspScalarBudget

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ZeroCuspTransfer
open WP.External CriticalCountProof Polynomial Finset Real

/-- Fixed-order cusp polynomiality extends a positive-cusp coefficient norm to zero cusps. -/
theorem coefficient_norm_all_cusps_of_polynomiality (κ : HuangCoefficients) (b : HuangBump)
    (hpoly : ∀ (j : ℕ), 1 ≤ j → ∀ f : HuangTestSpace, ∃ q : Polynomial ℝ,
      q.natDegree ≤ j + 1 ∧ ∀ n : ℕ, q.eval (n : ℝ) = κ j n f)
    (C D : ℕ) (hC : 1 ≤ C)
    (hnorm : ∀ (i Q n : ℕ) (p : Polynomial ℝ), 2 ≤ i → 1 ≤ Q → 1 ≤ n →
      (Polynomial.X * p).natDegree ≤ Q →
      |κ (i - 1) n (huangPolynomialTest b (Polynomial.X * p))| ≤
        (n + 1 : ℝ) ^ i * ((C * (Q + i) : ℕ) : ℝ) ^ (D * i) * huangPolynomialNorm b p) :
    ∃ C0 cf : ℕ, 2 ≤ C0 ∧ 2 ≤ cf ∧
      ∀ (i Q n : ℕ) (p : Polynomial ℝ), 2 ≤ i → 1 ≤ Q →
        (Polynomial.X*p).natDegree ≤ Q →
        |κ (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
          (n+1:ℝ)^i * (((C0*(Q+i):ℕ):ℝ)^((2*cf+4)*i)) * huangPolynomialNorm b p := by
  obtain ⟨L,B,_hL,_hB,ha,ht⟩ := actual_bump_tests b
  refine ⟨2*C,D+2,by omega,by omega,?_⟩
  intro i Q n p hi hQ hp
  have ha0 : 0 ≤ huangMultiplierA b := by linarith
  have hN : 0 ≤ huangPolynomialNorm b p := (huangPolynomialBound_norm b p ha0).1
  have hDeq : 2*(D+2)+4=2*D+8 := by omega
  rw [hDeq]
  by_cases hn : n=0
  · subst n
    let f : HuangTestSpace := polynomialTestInSpace b L B ht (Polynomial.X*p)
    obtain ⟨q,hdeg,hvalues⟩ := hpoly (i-1) (by omega) f
    have hdeg' : q.natDegree ≤ i := by omega
    have hvalues' (k : ℕ) : q.eval (k:ℝ)=
        κ (i-1) k (huangPolynomialTest b (Polynomial.X*p)) := by
      simpa only [f,polynomialTestInSpace_coe] using hvalues k
    let B0 : ℝ := (i+2:ℝ)^i * (((C*(Q+i):ℕ):ℝ)^(D*i)) * huangPolynomialNorm b p
    have hB0 : 0 ≤ B0 := by dsimp [B0];positivity
    have hpos (k : ℕ) (hk : k∈Icc 1 (i+1)) : |q.eval (k:ℝ)| ≤ B0 := by
      rw [hvalues']
      have h := hnorm i Q k p hi hQ (mem_Icc.mp hk).1 hp
      have hkR : (k+1:ℝ) ≤ (i+2:ℝ) := by
        have hh := (mem_Icc.mp hk).2
        exact_mod_cast (show k+1 ≤ i+2 by omega)
      calc
        _ ≤ _ := h
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkR i) (by positivity)) hN
    have hz := polynomial_zero_bound_from_positive q i hdeg' B0 hB0 hpos
    have hz' : |κ (i-1) 0 (huangPolynomialTest b (Polynomial.X*p))| ≤
        (((2*C*(Q+i):ℕ):ℝ)^((2*D+8)*i))*huangPolynomialNorm b p := by
      have hval0 := hvalues' 0
      simp only [Nat.cast_zero] at hval0
      rw [hval0] at hz
      calc
        _ ≤ _ := hz
        _ = (((i+1:ℝ)^(i+1)*(i+2:ℝ)^i)*(((C*(Q+i):ℕ):ℝ)^(D*i)))*
            huangPolynomialNorm b p := by dsimp [B0];ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (zero_cusp_factor_budget C D i Q hC hi hQ) hN
    simpa only [Nat.cast_zero,zero_add,one_pow,one_mul] using hz'
  · have hn1 : 1 ≤ n := by omega
    have h := hnorm i Q n p hi hQ hn1 hp
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coefficient_scale_enlarge C D i Q hC hQ) (by positivity)) hN)

/-- The original choice-based coefficient norm, including the derived zero-cusp case. -/
theorem original_coefficient_norm_all_cusps {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ C0 cf : ℕ, 2 ≤ C0 ∧ 2 ≤ cf ∧
      ∀ (i Q n : ℕ) (p : Polynomial ℝ), 2 ≤ i → 1 ≤ Q →
        (Polynomial.X*p).natDegree ≤ Q →
        |originalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
          (n+1:ℝ)^i * (((C0*(Q+i):ℕ):ℝ)^((2*cf+4)*i)) * huangPolynomialNorm b p := by
  obtain ⟨C, D, hC, _, hnorm⟩ := original_coefficient_norm_exists G H A b
  exact coefficient_norm_all_cusps_of_polynomiality (originalCoefficients G H A) b
    (original_cusp_polynomiality G H A) C D hC hnorm

end WP.V5.Spectral.ZeroCuspTransfer
