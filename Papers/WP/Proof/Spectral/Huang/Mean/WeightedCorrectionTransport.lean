import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtensionObjects
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalCorrectionLimits

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External CriticalCountProof Real Filter Polynomial MeasureTheory
open scoped _root_.Topology

lemma original_polynomial_eq_actual {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) (n : ℕ) (p : Polynomial ℝ) :
    originalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p)) =
      firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p)) := by
  obtain ⟨L,B,_hL,_hB,_ha,ht⟩ := actual_bump_tests b
  simpa only [polynomialTestInSpace_coe] using
    (firstCorrection_eq_original G H A n (polynomialTestInSpace b L B ht (Polynomial.X*p))).symm

namespace SourceWeightedExtension
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H} {b : HuangBump}
  (d : SourceWeightedExtension G H A b)

lemma polynomial_actual (n : ℕ) (hn : 1 ≤ n) (p : Polynomial ℝ) :
    d.functional n (fun x => p.eval x) =
      firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p)) := by
  rw [d.polynomial n hn p,original_polynomial_eq_actual G H A b n p]

lemma W0_polynomial (p : Polynomial ℝ) :
    correctionW0 G H A (huangPolynomialTest b (Polynomial.X*p)) = d.W0 (fun x => p.eval x) := by
  simp only [W0,correctionW0,d.polynomial_actual 1 (by omega),
    d.polynomial_actual 2 (by omega),d.polynomial_actual 3 (by omega)]

lemma W1_polynomial (p : Polynomial ℝ) :
    correctionW1 G H A (huangPolynomialTest b (Polynomial.X*p)) = d.W1 (fun x => p.eval x) := by
  simp only [W1,correctionW1,d.polynomial_actual 1 (by omega),
    d.polynomial_actual 2 (by omega),d.polynomial_actual 3 (by omega)]

lemma W2_polynomial (p : Polynomial ℝ) :
    correctionW2 G H A (huangPolynomialTest b (Polynomial.X*p)) = d.W2 (fun x => p.eval x) := by
  simp only [W2,correctionW2,d.polynomial_actual 1 (by omega),
    d.polynomial_actual 2 (by omega),d.polynomial_actual 3 (by omega)]

lemma polynomial_functional_tendsto (n : ℕ) (hn : 1 ≤ n)
    (p : ℕ → Polynomial ℝ) (ξ : ℝ → ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hj : ∀ i, JetBound d.order (huangMultiplierA b) (fun x => (p i).eval x-ξ x) (e i)) :
    Tendsto (fun i => d.functional n (fun x => (p i).eval x)) atTop (𝓝 (d.functional n ξ)) := by
  have hdiff : Tendsto (fun i => d.functional n (fun x => (p i).eval x)-d.functional n ξ)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_)
      (show Tendsto (fun i => (d.normConstant*(n+1:ℝ)^2)*e i) atTop (𝓝 0) by
        simpa using he.const_mul (d.normConstant*(n+1:ℝ)^2))
    simpa only [Real.norm_eq_abs] using d.continuity n hn (fun x => (p i).eval x) ξ (e i)
      (by simpa using (p i).contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)) hξ (hj i)
  convert hdiff.add_const (d.functional n ξ) using 1
  · funext i
    ring
  · ring

end SourceWeightedExtension

/-- The highest-cusp contribution for growing polynomial tests converges to
Huang's actual exceptional measure. The normal jet-approximation premise is
explicit here and must be supplied by smooth approximation, not by a critical
mean or spectral-limit hypothesis. The same literal coefficient κ is retained. -/
theorem actual_polynomial_correction_eta_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump)
    (d : SourceWeightedExtension G H A b) (η : ExceptionalMeasureRepresentation d)
    (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun i => (n i : ℝ)/sqrt (g i : ℝ)) atTop (𝓝 c))
    (p : ℕ → Polynomial ℝ) (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hj : ∀ i, JetBound d.order (huangMultiplierA b) (fun x => (p i).eval x-ξ x) (e i)) :
    Tendsto (fun i => firstCorrection G H A (n i)
      (huangPolynomialTest b (Polynomial.X*p i))/(g i : ℝ)) atTop
        (𝓝 (c^2/2 * ∫ x : AboveOne, x.val*ξ x.val ∂η.eta)) := by
  have h1 := d.polynomial_functional_tendsto 1 (by omega) p ξ hξ.1 e he hj
  have h2 := d.polynomial_functional_tendsto 2 (by omega) p ξ hξ.1 e he hj
  have h3 := d.polynomial_functional_tendsto 3 (by omega) p ξ hξ.1 e he hj
  have h0' : Tendsto (fun i => correctionW0 G H A
      (huangPolynomialTest b (Polynomial.X*p i))) atTop (𝓝 (d.W0 ξ)) := by
    simp only [d.W0_polynomial,SourceWeightedExtension.W0]
    exact ((h1.const_mul 3).sub (h2.const_mul 3)).add h3
  have h1' : Tendsto (fun i => correctionW1 G H A
      (huangPolynomialTest b (Polynomial.X*p i))) atTop (𝓝 (d.W1 ξ)) := by
    simp only [d.W1_polynomial,SourceWeightedExtension.W1]
    exact ((h2.const_mul 3).sub (h1.const_mul 2)).sub h3
  have h2' : Tendsto (fun i => correctionW2 G H A
      (huangPolynomialTest b (Polynomial.X*p i))) atTop (𝓝 (d.W2 ξ)) := by
    simp only [d.W2_polynomial,SourceWeightedExtension.W2]
    exact (h3.sub (h2.const_mul 2)).add h1
  obtain ⟨L,B,_hL,_hB,_ha,ht⟩ := actual_bump_tests b
  have h := actual_varying_correction_limit G H A g n c hg hc
    (fun i => polynomialTestInSpace b L B ht (Polynomial.X*p i)) _ _ _
    (by simpa only [polynomialTestInSpace_coe] using h0')
    (by simpa only [polynomialTestInSpace_coe] using h1')
    (by simpa only [polynomialTestInSpace_coe] using h2')
  simpa only [polynomialTestInSpace_coe,(η.weighted ξ hξ).2] using h

end WP.V5.Spectral.CriticalMeanProof
