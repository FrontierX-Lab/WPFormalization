import Papers.WP.Proof.Spectral.Huang.Classical.HuangWeightedExtensionClassical
import Papers.WP.Proof.Spectral.Huang.Mean.SmoothTraceSequenceObjects
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalTestQuotient

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External MeasureTheory Real Filter
open scoped _root_.Topology

/-- Huang's positive exceptional measure, selected only from the independent
original weighted-distribution representation. Endpoint mass at a is allowed;
there is no funnel-energy or critical statistical assertion in its definition. -/
def eta2 {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) :
    Measure AboveOne := (sourceExceptionalMeasure G H A b).eta

/-- Accurate source target for Proposition critical-mean, with explicit
summability and expectation integrity. It is about the SAME actual S catalog;
its eventual integrability permits closed or inadmissible finite prefixes.
This definition alone proves no statistical statement. -/
def CriticalHuangMeanTarget {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (S : SpectralGeometry H) (b : HuangBump) (g n : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ,ExceptionalTest ψ →
    (∀ (i : ℕ) (X : G.Moduli (g i) (n i) (fun _=>0)),Summable (exceptionalTerm S b X ψ)) ∧
    (∀ᶠ i : ℕ in atTop,Integrable (fun X=>exceptionalStatistic S b X ψ)
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i=>expectedExceptionalStatistic G S b (g i) (n i) ψ) atTop
      (𝓝 (c^2/2 * ∫ x : AboveOne,ψ x.val ∂eta2 G H A b))

end WP.V5.Spectral.CriticalMeanProof
