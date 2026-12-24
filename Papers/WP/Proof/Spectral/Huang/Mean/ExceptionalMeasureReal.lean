import Papers.WP.Proof.Spectral.Huang.Classical.HuangWeightedExtensionClassical
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalMeanComplete

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Local.WPSource MeasureTheory Real Filter
open scoped _root_.Topology

/-- The literal zero-extension pushforward of the positive Radon measure on
(1,∞). It need not be locally finite at the excluded endpoint x=1. -/
def eta2Real {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) :
    Measure ℝ := Measure.map (fun x : AboveOne=>x.val) (eta2 G H A b)

lemma integral_eta2Real {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    (∫ x,ψ x ∂eta2Real G H A b)=(∫ x : AboveOne,ψ x.val ∂eta2 G H A b) :=
  integral_map measurable_subtype_coe.aemeasurable hψ.measurable.aestronglyMeasurable

lemma eta2_integrable_test {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump)
    (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ) :
    Integrable (fun x : AboveOne=>ψ x.val) (eta2 G H A b) := by
  have h := (sourceExceptionalMeasure G H A b).weighted (testQuotient ψ) (testQuotient_exceptional ψ hψ)
  have hc (x : AboveOne) : x.val*testQuotient ψ x.val=ψ x.val := congrFun (testQuotient_cancel ψ hψ) x.val
  simpa only [hc,eta2] using h.1

/-- Direct real-line integral form of the WHOLE source mean proposition.
The normal source B/W and actual same-surface L² realization remain explicit;
all critical limits are conclusions. No endpoint atom is silently removed. -/
theorem critical_actual_mean_spectrum_real {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (g n : ℕ → ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ) :
    (∀ (i : ℕ) (X : G.Moduli (g i) (n i) (fun _=>0)),Summable (exceptionalTerm S b X ψ)) ∧
    (∀ᶠ i : ℕ in atTop,Integrable (fun X=>exceptionalStatistic S b X ψ)
      (wpProbability G (g i) (n i))) ∧
    Tendsto (fun i=>expectedExceptionalStatistic G S b (g i) (n i) ψ) atTop
      (𝓝 (c^2/2 * ∫ x,ψ x ∂eta2Real G H A b)) := by
  have h := critical_actual_mean_spectrum G H A B W S R b g n c hg hc0 hc ψ hψ
  simpa only [integral_eta2Real G H A b ψ hψ.1.continuous] using h

end WP.V5.Spectral.CriticalMeanProof
