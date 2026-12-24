import Papers.WP.Proof.Spectral.Huang.Classical.HuangTraceScalars
import Papers.WP.Proof.Spectral.Huang.Detector.FixedBumpResponse
import Papers.WP.Proof.External.Classical.HuangActualPointwiseBinomialCount

noncomputable section
universe u v w
namespace WP.V5.Spectral.DetectorProof
open WP.External WP.V5.Local.WPSource Set MeasureTheory Real Polynomial ActualTraceReview OriginalDetector
variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W : ClassicalWPSource B)

/-- Independent detector construction/pointwise retained mass and the
independent first-correction response: Huang Lemma6.4,(6.26),Proposition6.12.
The scalar coefficient has no actual-genus restriction. No expected spectral
count or orbital-polynomial error bound is part of this statement. -/
theorem actual_detector_primitives (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (d : HuangPolynomialData G H A b) (ε : ℝ) (hε : 0<ε) (hεq : ε<1/4) :
    ∃ κ D F : ℝ,0<κ ∧ 1 ≤ D ∧ 0 ≤ F ∧ ∃ Q₀:ℕ,2 ≤ Q₀ ∧
      ∃ p:ℕ→Polynomial ℝ,
        (∀Q:ℕ,Q₀ ≤ Q →
          (Polynomial.X*p Q).natDegree ≤ Q ∧ HuangPolynomialBound b (p Q) D ∧
          (Polynomial.X*p Q).eval (huangMultiplierA b)=1 ∧
          realPolynomialNorm (p Q) ≤ D*exp (-κ*Q)) ∧
        (∀(n Q:ℕ),1 ≤ n → Q₀ ≤ Q →
          |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p Q))| ≤ F*(n+1:ℝ)^2) ∧
        ∀(g n Q:ℕ)(hg:3 ≤ g)(hn:1 ≤ n),Q₀ ≤ Q →
          ∀X:G.Moduli g n (fun _=>0),
            (huangPositiveCount S X (1/4-ε):ℝ) ≤
              4*actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q (p Q) d.length := by
  obtain ⟨F, hF, Q₀, hQ₀, hresp⟩ := detector_response G H A B W b d ε hε hεq
  obtain ⟨_, _, _, _, hκ, _, hs⟩ := Classical.binomial_scalar b ε hε hεq
  let a := huangMultiplierA b
  let θ := detectorTheta b ε
  let C := 2 / (a * θ)
  have hw : detectorWindowDegree b ε ≤ Q₀ := (le_max_left _ _).trans hQ₀
  refine ⟨detectorKappa b ε, max 1 C, F, hκ, le_max_left _ _, hF, Q₀,
    (le_max_left _ _).trans hw, detectorQuotient a θ, ?_, hresp, ?_⟩
  · intro Q hQ
    obtain ⟨hi, hd, hp, he, ha, _⟩ := hs Q (hw.trans hQ)
    refine ⟨hd, ⟨zero_le_one.trans (le_max_left _ _), fun x hx =>
      (hp.2 x hx).trans (le_max_right _ _)⟩, ?_, ?_⟩
    · rw [X_mul_detectorQuotient a θ Q hi]
      exact ha
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  intro g n Q hg hn hQ X
  exact Classical.actual_pointwise_binomial_count G H A B W S R b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩ ε hε hεq g n Q hg hn (hQ₀.trans hQ) X

end WP.V5.Spectral.DetectorProof
