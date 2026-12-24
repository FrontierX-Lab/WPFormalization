import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialOrbitalLinear
import Papers.WP.Proof.Spectral.Huang.Polynomial.OriginalCoefficientLinear

noncomputable section
universe u v w
namespace WP.V5.Spectral.CriticalCountProof
open WP.External Finset Polynomial

/-- The source order i uses the actual inverse-genus coefficient i-1.
In particular order one is the literal leading orbital integral. -/
def polynomialCoefficientLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (κ : HuangCoefficients) (C n : ℕ) (h : OriginalOrbitalExpansion G H κ C)
    (b : HuangBump) (L B : ℝ)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (i : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
  (orbitalCoefficientLinear G H A κ C n h (i-1)).comp (polynomialTestInSpace b L B ht)

lemma polynomialCoefficientLinear_apply {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (κ : HuangCoefficients) (C n : ℕ) (h : OriginalOrbitalExpansion G H κ C)
    (b : HuangBump) (L B : ℝ)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (i : ℕ) (hi : 2 ≤ i) (p : Polynomial ℝ) :
    polynomialCoefficientLinear G H A κ C n h b L B ht i p =
      κ (i-1) n (huangPolynomialTest b p) := by
  change orbitalCoefficientLinear G H A κ C n h (i-1) (polynomialTestInSpace b L B ht p)=_
  rw [orbitalCoefficientLinear_apply G H A κ C n h (i-1) (by omega)]
  rw [polynomialTestInSpace_coe]

lemma polynomialCoefficientLinear_one {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (κ : HuangCoefficients) (C n : ℕ) (h : OriginalOrbitalExpansion G H κ C)
    (b : HuangBump) (L B : ℝ)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (p : Polynomial ℝ) :
    polynomialCoefficientLinear G H A κ C n h b L B ht 1 p =
      huangLeadingOrbital (huangPolynomialTest b p) := by
  change huangLeadingOrbital (polynomialTestInSpace b L B ht p)=_
  rw [polynomialTestInSpace_coe]

lemma polynomial_coefficient_series {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (κ : HuangCoefficients) (C n : ℕ) (h : OriginalOrbitalExpansion G H κ C)
    (b : HuangBump) (L B : ℝ)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (p : Polynomial ℝ) (Q : ℕ) (x : ℝ) :
    (∑i∈Icc 1 (Q+1),polynomialCoefficientLinear G H A κ C n h b L B ht i p/x^(i-1)) =
      huangLeadingOrbital (huangPolynomialTest b p)+
        ∑j∈Icc 1 Q,κ j n (huangPolynomialTest b p)/x^j := by
  let f : HuangTestSpace := polynomialTestInSpace b L B ht p
  have he : (∑i∈Icc 1 (Q+1),polynomialCoefficientLinear G H A κ C n h b L B ht i p/x^(i-1)) =
      ∑j∈range (Q+1),orbitalSeriesCoefficient κ n j f/x^j := by
    symm
    apply sum_bij (fun j _ => j+1)
    · intro j hj
      simp only [mem_range] at hj
      simp only [mem_Icc]
      omega
    · intro j hj k hk h
      omega
    · intro i hi
      simp only [mem_Icc] at hi
      refine ⟨i-1,?_,?_⟩
      · simp only [mem_range]
        omega
      · omega
    · intro j hj
      rfl
  rw [he,orbital_series_sum]
  change huangLeadingOrbital (polynomialTestInSpace b L B ht p)+
    ∑j∈Icc 1 Q,κ j n (polynomialTestInSpace b L B ht p)/x^j = _
  rw [polynomialTestInSpace_coe]

end WP.V5.Spectral.CriticalCountProof
