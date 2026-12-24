import Papers.WP.Proof.Spectral.Huang.Mean.SmoothTraceExpectation
import Papers.WP.Proof.Spectral.Huang.Mean.PolynomialTraceRemainder

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Local.WPSource CriticalCountProof DetectorProof
open Set MeasureTheory Real Polynomial

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)

/-- Complete own smooth EXPECTED trace comparison, before any critical
asymptotic estimate. The normal orbital base error and actual polynomial
remainder will both be supplied by the already proved critical chain. -/
theorem expected_smooth_trace_budget_core (b : HuangBump) (d : HuangPolynomialData G H A b)
    (Z : ℝ) (hZ : 0≤Z) :
    ∃ C : ℝ,1≤C ∧ ∀ (ξ : ℝ → ℝ),(∀ x ∈ Icc 0 (1:ℝ), ξ x=0) →
      ∀ (g n Q : ℕ) (hg : 3≤g) (_hn : 1≤n) (_hQ : 1≤Q),
        IsProbabilityMeasure (wpProbability G g n) →
        ∀ (p : Polynomial ℝ) (δ : ℝ),0≤δ →
          (Polynomial.X*p).natDegree≤Q → HuangPolynomialBound b p Z →
          (∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) →
          huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n 0
            (huangConvolutionTest b 1) d.length≤(g:ℝ) →
          (Measurable (fun X : G.Moduli g n (fun _=>0) =>
            smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q (fun x=>x*ξ x))) →
          (∀ X : G.Moduli g n (fun _=>0),
            |smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q (fun x=>x*ξ x)-
              actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length| ≤
              δ*actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length) →
          Integrable (fun X=>smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
            (fun x=>x*ξ x)) (wpProbability G g n) ∧
          |(∫ X,smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
              (fun x=>x*ξ x) ∂wpProbability G g n)-
            firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))/(g:ℝ)|≤
            C*(((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*δ+huangPolynomialRemainder G H A b g n Q p d.length+
              (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)) := by
  obtain ⟨C0,hC0,hmoment⟩ := first_trace_expectation_budget G H A B W b d
  obtain ⟨K,hK,hpoly⟩ := polynomial_trace_remainder_budget_flat G H A B W b d
  let a := huangMultiplierA b
  have ha : 0≤a := by dsimp [a];linarith [d.multiplier_gt_one]
  let C := C0+K+a*Z+1
  refine ⟨C,by dsimp [C];nlinarith [mul_nonneg ha hZ],?_⟩
  intro ξ hξ g n Q hg hn hQ hprob p δ hδ hdeg hp happrox hbase hMeas hBound
  let := hprob
  have hs := smooth_trace_expectation_comparison_core G H A B W S R b d ξ g n Q hg hn hQ
    p hdeg δ hMeas hBound
  have hm := hmoment g n Q hg hn hQ hprob hbase
  have hc := hpoly ξ hξ g n Q hg hn hQ hprob p δ Z hδ hdeg hp happrox
  refine ⟨hs.1,?_⟩
  let D : ℝ := (g:ℝ)+(n:ℝ)*(Q:ℝ)^2
  let E := huangPolynomialRemainder G H A b g n Q p d.length
  let corr := (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)
  have hD : 0≤D*δ := by dsimp [D];positivity
  have hE : 0≤E := abs_nonneg _
  have hcorr : 0≤corr := by
    dsimp [corr]
    exact div_nonneg (Nat.cast_nonneg _) (mul_pos (surfaceArea_pos g n hg)
      (by have hY:=truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one]);linarith)).le
  have hC : C0+K≤C ∧ 1≤C ∧ a*Z≤C := by
    dsimp [C]
    have hz := mul_nonneg ha hZ
    constructor
    · linarith
    · constructor <;>linarith
  have hs' : |(∫ X,smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
      (fun x=>x*ξ x) ∂wpProbability G g n)-
      (∫ X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length ∂wpProbability G g n)|≤
      C0*(D*δ) := by
    calc
      _ ≤ _ := hs.2
      _ ≤ δ*(C0*D) := mul_le_mul_of_nonneg_left hm hδ
      _ = _ := by ring
  have ht := abs_sub_le
    (∫ X,smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
      (fun x=>x*ξ x) ∂wpProbability G g n)
    (∫ X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length ∂wpProbability G g n)
    (firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))/(g:ℝ))
  calc
    _ ≤ _ := ht
    _ ≤ (C0+K)*(D*δ)+E+(a*Z)*corr := by dsimp only [D,E,a,corr] at *;linarith
    _ ≤ C*(D*δ)+C*E+C*corr :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC.1 hD)
        (le_mul_of_one_le_left hE hC.2.1)) (mul_le_mul_of_nonneg_right hC.2.2 hcorr)
    _ = _ := by dsimp only [D,E,corr];ring

/-- Expected source budget for the original separated-support subclass. -/
theorem expected_smooth_trace_budget (b : HuangBump) (d : HuangPolynomialData G H A b)
    (Z : ℝ) (hZ : 0≤Z) :
    ∃ C : ℝ,1≤C ∧ ∀ (ξ : ℝ → ℝ),ExceptionalTest ξ →
      ∀ (g n Q : ℕ) (hg : 3≤g) (_hn : 1≤n) (_hQ : 1≤Q),
        IsProbabilityMeasure (wpProbability G g n) →
        ∀ (p : Polynomial ℝ) (δ : ℝ),0≤δ →
          (Polynomial.X*p).natDegree≤Q → HuangPolynomialBound b p Z →
          (∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) →
          huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n 0
            (huangConvolutionTest b 1) d.length≤(g:ℝ) →
          Integrable (fun X=>smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
            (fun x=>x*ξ x)) (wpProbability G g n) ∧
          |(∫ X,smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
              (fun x=>x*ξ x) ∂wpProbability G g n)-
            firstCorrection G H A n (huangPolynomialTest b (Polynomial.X*p))/(g:ℝ)|≤
            C*(((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*δ+huangPolynomialRemainder G H A b g n Q p d.length+
              (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)) := by
  obtain ⟨C,hC,h⟩ := expected_smooth_trace_budget_core G H A B W S R b d Z hZ
  refine ⟨C,hC,?_⟩
  intro ξ hξ g n Q hg hn hQ hprob p δ hδ hdeg hnorm happrox hbase
  exact h ξ (fun x hx => exceptionalTest_zero_below_one ξ hξ x hx.2) g n Q hg hn hQ hprob
    p δ hδ hdeg hnorm happrox hbase
    ((smooth_trace_measurable G H A B W S R b ξ hξ g n hg hn d.length d.length_ge_one Q hQ).2)
    (fun X => (smooth_compression_domination G H A B W S R b d ξ hξ g n Q hg hn hQ X).2 p δ hδ happrox)

/-- Own expectation-level deletion of the actual retained-mass weights.
The finite spectral algebra was already proved; this is its integral bridge.
Count integrability and smooth integrability are discharged by the actual
producers in the final mean theorem, not added as statistical fields. -/
theorem expected_retained_trace_loss (b : HuangBump) (d : HuangPolynomialData G H A b)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (ε F : ℝ) (hε : 0<ε) (hεq : ε<1/4)
    (hF : 0≤F) (hbound : ∀ x : ℝ,|x*ξ x|≤F)
    (hwindow : ∀ ell : ℝ,0<ell → ell<1/4 → 1/4-ε<ell →
      exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell)=0)
    (g n Q : ℕ) (hg : 3≤g) (hn : 1≤n) (hQ : 1≤Q)
    (hiCount : Integrable (fun X=>(huangPositiveCount S X (1/4-ε):ℝ)) (wpProbability G g n))
    (hiSmooth : Integrable (fun X=>smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
      (fun x=>x*ξ x)) (wpProbability G g n)) :
    Integrable (fun X=>exceptionalStatistic S b X (fun x=>x*ξ x)) (wpProbability G g n) ∧
    |expectedExceptionalStatistic G S b g n (fun x=>x*ξ x)-
      (∫ X,smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
        (fun x=>x*ξ x) ∂wpProbability G g n)|≤
      F*exp (-(2*sqrt ε*d.length)*(Q:ℝ))*huangExpectedPositiveCount G S g n (1/4-ε) := by
  have hm := (smooth_trace_measurable G H A B W S R b ξ hξ g n hg hn d.length d.length_ge_one Q hQ).1
  have hi : Integrable (fun X=>exceptionalStatistic S b X (fun x=>x*ξ x)) (wpProbability G g n) := by
    apply (hiCount.const_mul F).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun X => by
      simpa only [Real.norm_eq_abs] using exceptionalStatistic_abs_le_count S R b X
        (fun x=>x*ξ x) (1/4-ε) F (by linarith) hF hbound hwindow
  refine ⟨hi,?_⟩
  have hpoint (X : G.Moduli g n (fun _=>0)) := actual_retained_trace_loss A B W S R g n Q hg hn hQ
    X b d.length ε F d.length_ge_one hε hεq hF (fun x=>x*ξ x) hbound hwindow
  have hnorm := norm_integral_le_of_norm_le
    (f := fun X=>exceptionalStatistic S b X (fun x=>x*ξ x)-
      smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q (fun x=>x*ξ x))
    (hiCount.const_mul (F*exp (-(2*sqrt ε*d.length)*(Q:ℝ)) ))
    (Filter.Eventually.of_forall fun X=>by simpa only [Real.norm_eq_abs] using hpoint X)
  simpa only [Real.norm_eq_abs,integral_sub hi hiSmooth,integral_const_mul,
    expectedExceptionalStatistic,huangExpectedPositiveCount] using hnorm

end WP.V5.Spectral.CriticalMeanProof
