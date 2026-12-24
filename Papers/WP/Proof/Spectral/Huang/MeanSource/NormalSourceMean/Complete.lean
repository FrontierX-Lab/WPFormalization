import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Weighted
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.RealizedMeanComplete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.NormalSourceMean
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof
  CriticalMeanSource DetectorProof ActualTraceReview MeasureTheory Real Filter
open scoped _root_.Topology

/-- Read the unweighted limit from the proved counts on the same sequence. -/
theorem actual_source_critical_mean_with_data_from_sequence_count {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (V : ActualExceptionalRealization G H A b)
    (g n : ℕ→ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (hCount : ∀ ε : ℝ, 0<ε → ε<1/4 → SequenceWindowCountBound G S g n (1/4-ε)) :
    RealizedMeanTarget G H A S b V g n c := by
  intro ψ hψ
  let ξ := testQuotient ψ
  have hξ : ExceptionalTest ξ := testQuotient_exceptional ψ hψ
  have hcancel : (fun x : ℝ=>x*ξ x)=ψ := testQuotient_cancel ψ hψ
  have hcancelVal (x : AboveOne) : x.val*ξ x.val=ψ x.val := congrFun hcancel x.val
  have hm := critical_mean_with_realization_weighted_from_sequence_count G H A B W D S R b d V
    g n c hg hc0 hc hCount ξ hξ
  refine ⟨?_,?_,?_⟩
  · obtain ⟨ε,_F,hε,_hεq,_hF,_hbound,hwindow⟩ :=
      MultiplierWindow.multiplier_test_window_proved b ξ hξ
    intro i X
    have h := exceptional_terms_summable S R b X (fun x=>x*ξ x) (1/4-ε) (by linarith)
      (fun ell hpos hquarter=>(hwindow ell hpos hquarter).2)
    simpa only [hcancel] using h
  · simpa only [hcancel] using hm.1
  · rw [V.integral_measureOnReal ψ hψ.1.continuous]
    simpa only [hcancel,hcancelVal] using hm.2

/-- Complete OWN critical mean for the literal actual statistic, with the
ordinary actual finite-order/Radon characterization. All actual count,
polynomial and approximation inputs are proved by preceding consumers.
Only exact approved normal trace/detector/geometric scopes are consumed;
the old weak roots are unused and no common model instance is constructed. -/
theorem actual_source_critical_mean_with_data {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (V : ActualExceptionalRealization G H A b)
    (g n : ℕ→ℕ) (c : ℝ) (hg : Tendsto g atTop atTop) (hc0 : 0<c)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c)) :
    RealizedMeanTarget G H A S b V g n c :=
  actual_source_critical_mean_with_data_from_sequence_count G H A B W D S R b d V g n c hg hc0 hc
    (fun ε hε hεq => sequence_window_count_of_critical_expected_count g n c hg hc0 hc ε
      (critical_actual_expected_count G H A B W D S R b d (c+1) ε (by linarith) hε hεq))

/-- One actual characterized eta2 is constructed before every spectral
realization, critical sequence and test. The normal finite polynomial DATA
and finite-order extension are constructed inside the proof from the four
precise approved priors; no mean/count/desired-limit field is an input.
All n/sqrt(g)->c>0 sequences permit arbitrary finite initial prefixes. -/
theorem exists_actual_source_critical_mean_realization {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) :
    ∃ V : ActualExceptionalRealization G H A b,
      ∀ (S : SpectralGeometry H) (_R : HuangSpectralRealization G H A S)
        (g n : ℕ→ℕ) (c : ℝ), Tendsto g atTop atTop → 0<c →
        Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c) →
        RealizedMeanTarget G H A S b V g n c := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  obtain ⟨V⟩ := ActualMeanCorrection.exists_actual_source_exceptional_realization G H A B W D b
  refine ⟨V,?_⟩
  intro S R g n c hg hc0 hc
  exact actual_source_critical_mean_with_data G H A B W D S R b d V g n c hg hc0 hc

/-- Proposition 15.3 on the actual positive spectrum. The exceptional
measure is constructed from the physical critical trace, and the proved
native J.12 detector supplies the count bound used to remove retained mass. -/
theorem exists_actual_source_critical_mean_of_native_bruin {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B)
    (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (hNative : ∀ (ε : ℝ), 0<ε → ε<1/4 →
      NativeBruinDetectorSource.{u,v,w,z} A B W b d.length ε d.length_ge_one) :
    ∃ V : ActualExceptionalRealization G H A b,
      ∀ (g n : ℕ→ℕ) (c : ℝ), Tendsto g atTop atTop → 0<c →
        Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c) →
        RealizedMeanTarget G H A S b V g n c := by
  obtain ⟨V⟩ := exists_actual_exceptional_realization_of_actual_spectrum G H A B W D S R b d
  refine ⟨V,?_⟩
  intro g n c hg hc0 hc
  apply actual_source_critical_mean_with_data_from_sequence_count G H A B W D S R b d V g n c hg hc0 hc
  intro ε hε hεq
  exact sequence_window_count_of_critical_expected_count g n c hg hc0 hc ε
    (critical_actual_expected_count_of_native_bruin G H A B W D S R b d (c+1) ε
      (by linarith) hε hεq (hNative ε hε hεq))

end WP.V5.Spectral.NormalSourceMean
