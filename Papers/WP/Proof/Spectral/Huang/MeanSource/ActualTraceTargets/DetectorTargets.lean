import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorPolynomials
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.TraceTargets
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.CarrierTarget
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualExceptionalData

/-! Uninhabited proposal components, not new assumptions of a theorem and not
new ordinary licenses. Scalar/binomial and pointwise compression statements
are separated from the desired degree-independent response, which remains
an OWN composition obligation. No growing-cusp estimate appears here. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ActualTraceReview
open WP.External WP.V5.Local.WPSource DetectorProof CriticalMeanProof CriticalMeanSource
open Set MeasureTheory Real Polynomial

/-- Only three fixed-n restrictions of the actual E are needed after the
proved exact quadratic interpolation. A possible mass at a is allowed. -/
def fixedThreeExceptionalMeasuresTarget {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (_D:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered) : Prop :=
  ∀ (b:HuangBump) (E:ActualWeightedExtension G H A b) (n:ℕ),n∈Finset.Icc 1 3 →
    ∃ μ:Measure AboveOne,IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ {x|huangMultiplierA b<x.val}=0 ∧
      ∀ ξ:ℝ→ℝ,ExceptionalTest ξ →
        Integrable (fun x:AboveOne=>x.val*ξ x.val) μ ∧
        E.functional n ξ=∫ x:AboveOne,x.val*ξ x.val ∂μ

/-- Exact Huang6.14-6.18 scalar detector. The polynomial and quotient are
literal finite binomial sums; there is no arbitrary detector-family field. -/
def binomialScalarTarget : Prop :=
  ∀ (b:HuangBump) (ε:ℝ),0<ε → ε<1/4 →
    let a:=huangMultiplierA b
    let beta:=detectorBeta b ε
    let theta:=detectorTheta b ε
    let κ:=detectorKappa b ε
    let C0:=2/(a*theta)
    1<beta ∧ beta<a ∧ 0<theta ∧ theta<1 ∧ 0<κ ∧ 0<C0 ∧
      ∀ Q:ℕ,detectorWindowDegree b ε≤Q →
        1≤detectorIndex theta Q ∧ (Polynomial.X*detectorQuotient a theta Q).natDegree≤Q ∧
        HuangPolynomialBound b (detectorQuotient a theta Q) C0 ∧
        realPolynomialNorm (detectorQuotient a theta Q)≤C0*exp (-κ*Q) ∧
        (detectorPolynomial a theta Q).eval a=1 ∧
        (∀ x∈Icc 0 a,0≤(detectorPolynomial a theta Q).eval x ∧
          (detectorPolynomial a theta Q).eval x≤1) ∧
        ∀ x∈Icc beta a,1-exp (-8*κ*Q)≤(detectorPolynomial a theta Q).eval x

/-- Source6.69 plus iterated Markov, at arbitrary finite jet order. It is a
standalone scalar proposition: no surface, WP law or desired response bound. -/
def binomialBelowTransitionJetsTarget : Prop :=
  ∀ (a theta:ℝ),1<a → 1/a<theta → theta<1 →
    ∀ (m:ℕ) (r:ℝ),0<r → r<a*theta →
      ∃ C γ:ℝ,0<C ∧ 0<γ ∧ ∃ Q0:ℕ,1≤Q0 ∧
        ∀ (Q : ℕ), Q0 ≤ Q → ∀ (j : ℕ), j ≤ m → ∀ x ∈ Icc 0 r,
          |iteratedDeriv j (fun y=>(detectorQuotient a theta Q).eval y) x|≤
            C*(Q:ℝ)^(2*m)*exp (-γ*Q)

/-- Classical pointwise positive spectral compression/retained-mass
consequence at the exact source cutoff. No expected count, orbital remainder,
coefficient norm, critical domain or probability conclusion is assumed. -/
def pointwiseBinomialCountTarget {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B) : Prop :=
  ∀ (S:SpectralGeometry H) (_R:HuangSpectralRealization G H A S)
    (b:HuangBump) (L:ℝ),1≤L →
    (∃ B0:ℝ,0≤B0 ∧ ∀ j:ℕ,1≤j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B0) →
    ∀ ε:ℝ,0<ε → ε<1/4 →
    ∀ (g n Q:ℕ) (_hg:3≤g) (_hn:1≤n),detectorDegreeThreshold b L ε≤Q →
    ∀ X0:G.Moduli g n (fun _=>0),
      (huangPositiveCount S X0 (1/4-ε):ℝ)≤
        4*actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X0 b Q
          (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q) L

end WP.V5.Spectral.ActualTraceReview
