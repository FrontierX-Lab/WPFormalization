import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Quadratic
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualExceptionalData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualMeanCorrection
open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Real Filter Polynomial MeasureTheory
open scoped _root_.Topology

/-- Actual polynomial dictionary plus the actual finite jet bound control any
proved C-infinity polynomial approximation. No original selector is used. -/
theorem actual_polynomial_functional_tendsto {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump}
    (E : ActualWeightedExtension G H A b) (n : ℕ) (hn : 1≤n)
    (p : ℕ→Polynomial ℝ) (ξ : ℝ→ℝ) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hj : ∀ i,JetBound (2*E.exponent+2) (huangMultiplierA b)
      (fun x=>(p i).eval x-ξ x) (e i)) :
    Tendsto (fun i=>E.functional n (fun x=>(p i).eval x)) atTop
      (𝓝 (E.functional n ξ)) := by
  have hdiff : Tendsto (fun i=>E.functional n (fun x=>(p i).eval x)-E.functional n ξ)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun i=>?_) (show Tendsto
      (fun i=>(E.normConstant*(n+1:ℝ)^2)*e i) atTop (𝓝 0) by
        simpa only [mul_zero] using he.const_mul (E.normConstant*(n+1:ℝ)^2))
    simpa only [Real.norm_eq_abs] using E.continuity n hn (fun x=>(p i).eval x) ξ (e i)
      (by simpa using (p i).contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)) hξ (hj i)
  convert hdiff.add_const (E.functional n ξ) using 1
  · funext i
    ring
  · ring

/-- The canonical polynomial correction converges to the second difference
of the fixed-cusp distributions, before any measure representation. -/
theorem actual_source_polynomial_correction_second_difference_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (E : ActualWeightedExtension G H A b)
    (g n : ℕ→ℕ) (c : ℝ) (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (p : ℕ→Polynomial ℝ) (ξ : ℝ→ℝ) (hξ : ExceptionalTest ξ)
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hj : ∀ i,JetBound (2*E.exponent+2) (huangMultiplierA b)
      (fun x=>(p i).eval x-ξ x) (e i)) :
    Tendsto (fun i=>firstCorrection G H A (n i)
      (huangPolynomialTest b (Polynomial.X*p i))/(g i:ℝ)) atTop
        (𝓝 (c^2/2*(E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ))) := by
  have h1 := actual_polynomial_functional_tendsto E 1 (by omega) p ξ hξ.1 e he hj
  have h2 := actual_polynomial_functional_tendsto E 2 (by omega) p ξ hξ.1 e he hj
  have h3 := actual_polynomial_functional_tendsto E 3 (by omega) p ξ hξ.1 e he hj
  have hdict (n : ℕ) (hn : 1≤n) (p : Polynomial ℝ) :
      firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))=
        E.functional n (fun x=>p.eval x) := (E.polynomial n hn p).symm
  have h0' : Tendsto (fun i=>correctionW0 G H A
      (huangPolynomialTest b (Polynomial.X*p i))) atTop
        (𝓝 (3*E.functional 1 ξ-3*E.functional 2 ξ+E.functional 3 ξ)) := by
    simp only [correctionW0,hdict 1 (by omega),hdict 2 (by omega),hdict 3 (by omega)]
    exact ((h1.const_mul 3).sub (h2.const_mul 3)).add h3
  have h1' : Tendsto (fun i=>correctionW1 G H A
      (huangPolynomialTest b (Polynomial.X*p i))) atTop
        (𝓝 (3*E.functional 2 ξ-2*E.functional 1 ξ-E.functional 3 ξ)) := by
    simp only [correctionW1,hdict 1 (by omega),hdict 2 (by omega),hdict 3 (by omega)]
    exact ((h2.const_mul 3).sub (h1.const_mul 2)).sub h3
  have h2' : Tendsto (fun i=>correctionW2 G H A
      (huangPolynomialTest b (Polynomial.X*p i))) atTop
        (𝓝 (E.functional 3 ξ-2*E.functional 2 ξ+E.functional 1 ξ)) := by
    simp only [correctionW2,hdict 1 (by omega),hdict 2 (by omega),hdict 3 (by omega)]
    exact (h3.sub (h2.const_mul 2)).add h1
  obtain ⟨L,T,_hL,_hT,_ha,ht⟩ := actual_bump_tests b
  have h := actual_source_varying_correction_limit G H A B W D g n c hg hc
    (fun i=>polynomialTestInSpace b L T ht (Polynomial.X*p i)) _ _ _
    (by simpa only [polynomialTestInSpace_coe] using h0')
    (by simpa only [polynomialTestInSpace_coe] using h1')
    (by simpa only [polynomialTestInSpace_coe] using h2')
  simpa only [polynomialTestInSpace_coe] using h

/-- The actual first-correction contribution converges to the exact eta2
pairing. Polynomial convergence is supplied by a normal jet approximation,
not by any asserted moment, spectral mean or limit law. -/
theorem actual_source_polynomial_correction_eta_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (V : ActualExceptionalRealization G H A b)
    (g n : ℕ→ℕ) (c : ℝ) (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (p : ℕ→Polynomial ℝ) (ξ : ℝ→ℝ) (hξ : ExceptionalTest ξ)
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0))
    (hj : ∀ i,JetBound (2*V.extension.exponent+2) (huangMultiplierA b)
      (fun x=>(p i).eval x-ξ x) (e i)) :
    Tendsto (fun i=>firstCorrection G H A (n i)
      (huangPolynomialTest b (Polynomial.X*p i))/(g i:ℝ)) atTop
        (𝓝 (c^2/2*∫ x : AboveOne,x.val*ξ x.val ∂V.eta)) := by
  rw [← (V.weighted ξ hξ).2]
  exact actual_source_polynomial_correction_second_difference_limit G H A B W D b V.extension
    g n c hg hc p ξ hξ e he hj

end WP.V5.Spectral.ActualMeanCorrection
