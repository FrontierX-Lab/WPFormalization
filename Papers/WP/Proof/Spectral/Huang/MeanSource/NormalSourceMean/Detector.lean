import Papers.WP.Proof.External.Classical.HuangActualPointwiseBinomialCount
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspResponse
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorCountNative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.NormalSourceMean
open WP.External WP.V5.Local.WPSource DetectorProof ActualTraceReview Real Polynomial

/-- Scalar, first correction, and pointwise data for the literal cusped
detector family. The common constants precede all cutoffs and surfaces. -/
abbrev SourceDetectorFamily {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (S:SpectralGeometry H) (b:HuangBump) (L ε:ℝ) : Prop :=
    ∃ κ D F:ℝ,0<κ ∧ 1≤D ∧ 0≤F ∧ ∃ Q0:ℕ,2≤Q0 ∧
      ∃ p:ℕ→Polynomial ℝ,
        (∀ Q:ℕ,Q0≤Q → (Polynomial.X*p Q).natDegree≤Q ∧ HuangPolynomialBound b (p Q) D ∧
          (Polynomial.X*p Q).eval (huangMultiplierA b)=1 ∧ realPolynomialNorm (p Q)≤D*exp (-κ*Q)) ∧
        (∀ n Q:ℕ,1≤n → Q0≤Q →
          |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p Q))|≤F*(n+1:ℝ)^2) ∧
        ∀ (g n Q:ℕ) (hg:3≤g) (hn:1≤n),Q0≤Q →
          ∀ X:G.Moduli g n (fun _=>0),(huangPositiveCount S X (1/4-ε):ℝ)≤
            4*actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q (p Q) L

private theorem actual_source_detector_family_of_cusped_count {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (S:SpectralGeometry H) (b:HuangBump)
    (d:HuangPolynomialData G H A b) (ε:ℝ) (hε:0<ε) (hεq:ε<1/4)
    (hResponse : ActualResponse.ActualDetectorResponseBound A b ε)
    (hPoint : ∀ (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n),
      detectorDegreeThreshold b d.length ε ≤ Q → ∀ X : G.Moduli g n (fun _ => 0),
      (huangPositiveCount S X (1/4-ε) : ℝ) ≤
        4*actualRemovedTrace A B W g n (by unfold WP.Stable; omega) X b Q
          (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q) d.length) :
    SourceDetectorFamily G H A B W S b d.length ε := by
  let a:=huangMultiplierA b
  let theta:=detectorTheta b ε
  let κ:=detectorKappa b ε
  let C0:ℝ:=2/(a*theta)
  let amp:ℝ:=max 1 C0
  let Q0:=detectorDegreeThreshold b d.length ε
  let p:ℕ→Polynomial ℝ:=fun Q=>detectorQuotient a theta Q
  obtain ⟨_hbeta,_hbetaa,_htheta,_htheta1,hκ,hC0,hscalar⟩ := Classical.binomial_scalar b ε hε hεq
  obtain ⟨F,hF,hresponse⟩ := hResponse
  have hQw:detectorWindowDegree b ε≤Q0 := le_max_left _ _
  have hQ2:2≤Q0 := (le_max_left _ _).trans hQw
  have hamp:1≤amp := le_max_left _ _
  have hC: C0≤amp := le_max_right _ _
  refine ⟨κ,amp,F,hκ,hamp,hF.le,Q0,hQ2,p,?_,?_,?_⟩
  · intro Q hQ
    have hs:=hscalar Q (hQw.trans hQ)
    refine ⟨hs.2.1,⟨by linarith,fun x hx=>(hs.2.2.1.2 x hx).trans hC⟩,?_,?_⟩
    · rw [X_mul_detectorQuotient a theta Q hs.1]
      exact hs.2.2.2.2.1
    · exact hs.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC (exp_pos _).le)
  · intro n Q hn hQ
    exact (hresponse n Q hn (hQw.trans hQ)).1
  · intro g n Q hg hn hQ X
    exact hPoint g n Q hg hn hQ X

/-- The source detector assembly with the legacy pointwise count input. -/
theorem actual_source_detector_primitives {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (Dsrc:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S:SpectralGeometry H) (R:HuangSpectralRealization G H A S) (b:HuangBump)
    (d:HuangPolynomialData G H A b) (ε:ℝ) (hε:0<ε) (hεq:ε<1/4) :
    SourceDetectorFamily G H A B W S b d.length ε :=
  actual_source_detector_family_of_cusped_count G H A B W S b d ε hε hεq
    (ActualResponse.actual_degree_independent_detector_response G H A B W Dsrc b ε hε hεq)
    (Classical.actual_pointwise_binomial_count G H A B W S R b d.length d.length_ge_one
      ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩ ε hε hεq)

/-- The scalar detector and actual bordered response are combined with
the proved native cusped pointwise count of J.12. -/
theorem actual_source_detector_primitives_of_native_bruin {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (Dsrc:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S:SpectralGeometry H) (R:HuangSpectralRealization G H A S) (b:HuangBump)
    (d:HuangPolynomialData G H A b) (ε:ℝ) (hε:0<ε) (hεq:ε<1/4)
    (hNative : NativeBruinDetectorSource.{u,v,w,z} A B W b d.length ε d.length_ge_one) :
    SourceDetectorFamily G H A B W S b d.length ε := by
  apply actual_source_detector_family_of_cusped_count G H A B W S b d ε hε hεq
    (actual_detector_response_of_fixed_cusp_trace G H A B W Dsrc S R b d ε hε hεq)
  intro g n Q hg hn hQ X
  exact actual_cusped_detector_count_of_native_bruin A B W S R g n Q
    (by unfold WP.Stable; omega) hn X b d.length ε d.length_ge_one hε hεq hNative hQ

end WP.V5.Spectral.NormalSourceMean
