import Papers.WP.Proof.Spectral.Huang.Mean.FiniteSpectralSums
import Papers.WP.Proof.Spectral.Huang.Mean.TraceApproximationScalars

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

/-- Own integral bridge. Pointwise spectral domination and the independently
proved actual polynomial trace integrability supply smooth-trace integrability
and its EXPECTED comparison; no expected comparison is externalized. -/
theorem smooth_trace_expectation_comparison_core (b : HuangBump) (d : HuangPolynomialData G H A b)
    (ξ : ℝ → ℝ) (g n Q : ℕ)
    (hg : 3≤g) (hn : 1≤n) (hQ : 1≤Q) [IsProbabilityMeasure (wpProbability G g n)]
    (p : Polynomial ℝ) (hdeg : (Polynomial.X*p).natDegree≤Q) (δ : ℝ)
    (hm : Measurable (fun X : G.Moduli g n (fun _=>0) =>
      smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q (fun x=>x*ξ x)))
    (hb : ∀ X : G.Moduli g n (fun _=>0),
      |smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q (fun x=>x*ξ x)-
        actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length| ≤
        δ*actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length) :
    Integrable (fun X => smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
      (fun x=>x*ξ x)) (wpProbability G g n) ∧
    |(∫ X,smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
        (fun x=>x*ξ x) ∂wpProbability G g n)-
      (∫ X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length
        ∂wpProbability G g n)|≤
      δ*(∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length ∂wpProbability G g n) := by
  have hp := (trace_integrable_and_expectation G H A B W b d g n Q hg hn hQ p hdeg).1
  have hf := (full_trace_integrable_expectation G H A B W b d g n Q hg hn hQ 1
    (by simpa using hQ)).1
  have hdiff : Integrable (fun X => smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b
      d.length Q (fun x=>x*ξ x)-
      actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length) (wpProbability G g n) := by
    apply (hf.const_mul δ).mono' (hm.aestronglyMeasurable.sub hp.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun X => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hb X
  have hs : Integrable (fun X => smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b
      d.length Q (fun x=>x*ξ x)) (wpProbability G g n) := by
    apply (hdiff.add hp).congr
    exact Filter.Eventually.of_forall fun X => by
      dsimp only [Pi.add_apply]
      ring
  refine ⟨hs,?_⟩
  have hi := norm_integral_le_of_norm_le
    (f := fun X => smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b
      d.length Q (fun x=>x*ξ x)-actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length)
    (hf.const_mul δ)
    (Filter.Eventually.of_forall fun X => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hb X)
  simpa only [Real.norm_eq_abs,integral_sub hs hp,integral_const_mul] using hi

/-- Expected comparison for separated exceptional tests. -/
theorem smooth_trace_expectation_comparison (b : HuangBump) (d : HuangPolynomialData G H A b)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (g n Q : ℕ)
    (hg : 3≤g) (hn : 1≤n) (hQ : 1≤Q) [IsProbabilityMeasure (wpProbability G g n)]
    (p : Polynomial ℝ) (hdeg : (Polynomial.X*p).natDegree≤Q) (δ : ℝ) (hδ : 0≤δ)
    (happrox : ∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) :
    Integrable (fun X => smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
      (fun x=>x*ξ x)) (wpProbability G g n) ∧
    |(∫ X,smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b d.length Q
        (fun x=>x*ξ x) ∂wpProbability G g n)-
      (∫ X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length
        ∂wpProbability G g n)|≤
      δ*(∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length ∂wpProbability G g n) := by
  exact smooth_trace_expectation_comparison_core G H A B W S R b d ξ g n Q hg hn hQ p hdeg δ
    ((smooth_trace_measurable G H A B W S R b ξ hξ g n hg hn d.length d.length_ge_one Q hQ).2)
    (fun X => (smooth_compression_domination G H A B W S R b d ξ hξ g n Q hg hn hQ X).2 p δ hδ happrox)

end WP.V5.Spectral.CriticalMeanProof
