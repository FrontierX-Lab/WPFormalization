import Papers.WP.Proof.Spectral.Huang.PositiveDensityTrace.Count
import Papers.WP.Proof.Spectral.Huang.ActualDomination.MeanUpper

/-! Normal source construction and actual closed-operator local counts.
Only the original fixed-h orbital estimate is an explicit statistical input;
no limiting measure, trace/count estimate or probability law is a field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityTrace
open WP.External CriticalCountProof CriticalMeanProof DetectorProof MeasureTheory Real Set Filter
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology ENNReal

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
include G H A B W D

/-- The common source datum is actually constructed from SAME normalB/W/D.
The n<=g restriction of the old critical first-moment lemma is absent. -/
theorem source_actual_positive_trace_budget (b : HuangBump) :
    ∃ d : HuangPolynomialData G H A b, ∀ (U M : ℝ), 0 ≤ U → 0 ≤ M →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n Q : ℕ) (hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q),
        (n : ℝ) ≤ U*(g : ℝ) →
        (∫ X : G.Moduli g n (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(g : ℝ) →
        Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length)
          (wpProbability G g n) ∧
        (∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length ∂wpProbability G g n) ≤
          C*(g : ℝ)*(1+(Q : ℝ)) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  exact ⟨d,fun U M hU hM => actual_trace_linear_Q_from_base_orbital G H A B W b d U M hU hM⟩

/-- Actual source local expected counts, including all residual
multiplicities of the SAME positive closed operator. The comparison to the
Huang enumeration is proved by the already installed actual spectral bridge. -/
theorem source_actual_positive_density_local_count
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph) (b : HuangBump) :
    ∃ d : HuangPolynomialData G H A b, ∀ (U M t : ℝ), 0 ≤ U → 0 ≤ M → 0 < t → t < 1/4 →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n),
        (n : ℝ) ≤ U*(g : ℝ) →
        (∫ X : G.Moduli g n (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(g : ℝ) →
        (∫⁻ X, (actualLowPoint (literalFamily W hGraph g n (by unfold WP.Stable;omega))
          (R.lowCounting g n (by unfold WP.Stable;omega)) X).toMeasure {e | e.val ≤ t}
          ∂wpProbability G g n) ≤ ENNReal.ofReal (C*(g : ℝ)) := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  refine ⟨d,?_⟩
  intro U M t hU hM ht ht4
  obtain ⟨C,hC,hcount⟩ := actual_local_count_from_base_orbital G H A B W S RH b d U M t hU hM ht ht4
  refine ⟨C,hC,?_⟩
  intro g n hg hn hnU horb
  obtain ⟨hi,hmean⟩ := hcount g n hg hn hnU horb
  have hfirst := ActualDomination.actual_point_prefix_lintegral_le_huang_count
    A B W hGraph S RH R g n (by unfold WP.Stable;omega) t ht4
  have he : (∫⁻ X : G.Moduli g n (fun _ => 0), (huangPositiveCount S X t : ℝ≥0∞) ∂wpProbability G g n)=
      ENNReal.ofReal (huangExpectedPositiveCount G S g n t) := by
    simpa only [ENNReal.ofReal_natCast,huangExpectedPositiveCount] using
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun X => Nat.cast_nonneg (huangPositiveCount S X t)))).symm
  exact hfirst.trans (he.trans_le (ENNReal.ofReal_le_ofReal hmean))

end WP.V5.Spectral.PositiveDensityTrace
