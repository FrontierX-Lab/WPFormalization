import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Detector
import Papers.WP.Proof.Spectral.Huang.Detector.ActualRawCount
import Papers.WP.Proof.Spectral.Huang.Detector.SourceCountBridge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Spectral.NormalSourceMean
open WP.External WP.V5.Local.WPSource DetectorProof ActualTraceReview Set MeasureTheory Real Polynomial

/-- The exact expected-count budget after the detector trace has been
integrated, with the original signed orbital remainder. -/
abbrev SourceRawCountBound {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (S : SpectralGeometry H)
    (b : HuangBump) (L ε : ℝ) : Prop :=
    ∃κ C:ℝ,0<κ ∧ 1 ≤ C ∧ ∃Q₀:ℕ,2 ≤ Q₀ ∧ ∃p:ℕ→Polynomial ℝ,
      (∀Q:ℕ,Q₀ ≤ Q → (Polynomial.X*p Q).natDegree ≤ Q ∧ HuangPolynomialBound b (p Q) C) ∧
      ∀g n Q:ℕ,3 ≤ g → 1 ≤ n → Q₀ ≤ Q →
        Integrable (fun X => (huangPositiveCount S X (1/4-ε):ℝ)) (wpProbability G g n) ∧
        huangExpectedPositiveCount G S g n (1/4-ε) ≤
          C*(((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*exp (-κ*Q)+(n+1:ℝ)^2/(g:ℝ)+
            huangPolynomialRemainder G H A b g n Q (p Q) L+
            (n:ℝ)/(surfaceArea g n*truncationHeight L Q))

theorem normal_raw_count_detector_from_family {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (b : HuangBump)
    (d : HuangPolynomialData G H A b) (ε : ℝ)
    (hFamily : SourceDetectorFamily G H A B W S b d.length ε) :
    SourceRawCountBound G H A S b d.length ε := by
  obtain ⟨κ,D,F,hκ,hD,hF,Q₀,hQ₀,p,hp,hresponse,hpoint⟩ :=
    hFamily
  obtain ⟨I,J,M,hI,hJ,hM,hscalar⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  let K : ℝ := ((6*Real.pi+1)*I+J+M)*D
  have hK : 0 ≤ K := by dsimp [K];positivity
  let C : ℝ := max D (max 1 (4*(K+F+1)))
  have hDC : D ≤ C := le_max_left _ _
  have h1C : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h4C : 4*(K+F+1) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨κ,C,hκ,h1C,Q₀,hQ₀,p,?_,?_⟩
  · intro Q hQ
    exact ⟨(hp Q hQ).1,⟨(hp Q hQ).2.1.1.trans hDC,
      fun x hx => ((hp Q hQ).2.1.2 x hx).trans hDC⟩⟩
  · intro g n Q hg hn hQ
    have hQ1 : 1 ≤ Q := by omega
    have hg0 : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    have hn0 := Nat.cast_nonneg (α:=ℝ) n
    have ha := surfaceArea_pos g n hg
    have hY := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
    have hY0 : 0<truncationHeight d.length Q := by linarith
    have hrem : 0 ≤ huangPolynomialRemainder G H A b g n Q (p Q) d.length := abs_nonneg _
    by_cases hzero : G.wpMeasure g n (fun _=>0) univ=0
    · have hμzero : G.wpMeasure g n (fun _=>0)=0 := Measure.measure_univ_eq_zero.mp hzero
      have hμ : wpProbability G g n=0 := by simp [wpProbability,hμzero]
      refine ⟨by simp [hμ],?_⟩
      simp only [huangExpectedPositiveCount,hμ,integral_zero_measure]
      positivity
    · let := wpProbability_isProbabilityMeasure G g n (by unfold WP.Stable;omega) hzero
      have hci := expected_count_le_four_trace G H A B W S b d g n Q hg hn hQ1
        (p Q) (hp Q hQ).1 (1/4-ε) (hpoint g n Q hg hn hQ)
      refine ⟨hci.1,?_⟩
      have hform := (trace_integrable_and_expectation G H A B W b d g n Q hg hn hQ1
        (p Q) (hp Q hQ).1).2
      rw [(hp Q hQ).2.2.1,mul_one] at hform
      have hbase := ambient_degree_budget g n Q hg hQ1
      have hdet := (hp Q hQ).2.2.2
      obtain ⟨hIb,hPb,hMb⟩ := hscalar Q (p Q) hQ1 (hp Q hQ).1
      have hIv : |identityTerm b (p Q)| ≤ I*(D*exp (-κ*Q)) :=
        hIb.trans (mul_le_mul_of_nonneg_left hdet hI)
      have hPv : |parabolicTerm b (p Q) d.length Q| ≤ J*(Q:ℝ)^2*(D*exp (-κ*Q)) :=
        hPb.trans (mul_le_mul_of_nonneg_left hdet (by positivity))
      have hMv : |huangLeadingOrbital (huangPolynomialTest b (Polynomial.X*p Q))-1| ≤ M*(D*exp (-κ*Q)) := by
        rw [←(hp Q hQ).2.2.1]
        exact hMb.trans (mul_le_mul_of_nonneg_left hdet hM)
      have hgeom : |surfaceArea g n-(n:ℝ)/truncationHeight d.length Q| * |identityTerm b (p Q)|+
          (n:ℝ)*|parabolicTerm b (p Q) d.length Q|+
          |huangLeadingOrbital (huangPolynomialTest b (Polynomial.X*p Q))-1| ≤
          K*(((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*exp (-κ*Q)) := by
        have hh := geometric_scalar_budget (6*Real.pi+1) ((g:ℝ)+(n:ℝ)*(Q:ℝ)^2) (n:ℝ) ((Q:ℝ)^2)
          |surfaceArea g n-(n:ℝ)/truncationHeight d.length Q|
          (identityTerm b (p Q)) (parabolicTerm b (p Q) d.length Q)
          (huangLeadingOrbital (huangPolynomialTest b (Polynomial.X*p Q))-1)
          I J M D (exp (-κ*Q)) hbase.1 hn0 (abs_nonneg _) hI hJ hM
          (by linarith) (exp_pos _).le hbase.2.1
          (by simpa only [mul_assoc] using hIv)
          (removed_area_budget g n Q hg hQ1 _ hY)
          (by simpa only [mul_assoc] using hPv) (by simpa only [mul_assoc] using hMv)
        exact hh
      have hk := div_le_div_of_nonneg_right (hresponse n Q hn hQ) hg0.le
      have hk' : |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p Q))|/(g:ℝ) ≤
          F*((n+1:ℝ)^2/(g:ℝ)) := by simpa only [mul_div_assoc] using hk
      have htriangle := raw_trace_triangle (surfaceArea g n)
        ((n:ℝ)/truncationHeight d.length Q) (n:ℝ) (parabolicTerm b (p Q) d.length Q)
        (identityTerm b (p Q)) (huangLeadingOrbital (huangPolynomialTest b (Polynomial.X*p Q)))
        (huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p Q))) (g:ℝ)
        (huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X*p Q)) ((Q:ℝ)*d.length))
        ((n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)) hg0.le hn0
      have hτ : (∫X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q (p Q) d.length ∂wpProbability G g n) ≤
          K*(((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*exp (-κ*Q))+
          F*((n+1:ℝ)^2/(g:ℝ))+huangPolynomialRemainder G H A b g n Q (p Q) d.length+
          (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q) := by
        rw [hform]
        dsimp [huangPolynomialRemainder]
        linarith only [htriangle,hgeom,hk']
      calc
        _ ≤ 4*(∫X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q (p Q) d.length ∂wpProbability G g n) := hci.2
        _ ≤ 4*(K*(((g:ℝ)+(n:ℝ)*(Q:ℝ)^2)*exp (-κ*Q))+
            F*((n+1:ℝ)^2/(g:ℝ))+huangPolynomialRemainder G H A b g n Q (p Q) d.length+
            (n:ℝ)/(surfaceArea g n*truncationHeight d.length Q)) := mul_le_mul_of_nonneg_left hτ (by norm_num)
        _ ≤ _ := absorb_raw_count_budget K F C _ _ _ _ hK hF (by positivity) (by positivity) hrem (by positivity) h4C


theorem normal_raw_count_detector {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (d : HuangPolynomialData G H A b) (ε : ℝ) (hε : 0<ε) (hεq : ε<1/4) :
    SourceRawCountBound G H A S b d.length ε :=
  normal_raw_count_detector_from_family G H A B W S b d ε
    (actual_source_detector_primitives G H A B W Dsrc S R b d ε hε hεq)

/-- The WP expectation of the actual count using the literal native J.12
detector, with no legacy pointwise count in the proof. -/
theorem normal_source_raw_count_detector_of_native_bruin {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (d : HuangPolynomialData G H A b) (ε : ℝ) (hε : 0<ε) (hεq : ε<1/4)
    (hNative : NativeBruinDetectorSource.{u,v,w,z} A B W b d.length ε d.length_ge_one) :
    SourceRawCountBound G H A S b d.length ε :=
  normal_raw_count_detector_from_family G H A B W S b d ε
    (actual_source_detector_primitives_of_native_bruin G H A B W Dsrc S R b d ε hε hεq hNative)

theorem normal_source_raw_count_detector {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered) (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (d : HuangPolynomialData G H A b) (ε : ℝ) (hε : 0 < ε) (hquarter : ε < 1 / 4) :
    ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧
      ∃ p : ℕ → Polynomial ℝ,
        (∀ Q : ℕ, Q₀ ≤ Q → (Polynomial.X * p Q).natDegree ≤ Q ∧ HuangPolynomialBound b (p Q) C) ∧
        ∀ g n Q : ℕ, 3 ≤ g → 1 ≤ n → Q₀ ≤ Q →
          Integrable (fun X => (huangPositiveCount S X (1 / 4 - ε) : ℝ)) (wpProbability G g n) ∧
          huangExpectedPositiveCount G S g n (1 / 4 - ε) ≤
            C * (((g : ℝ) + (n : ℝ) * (Q : ℝ) ^ 2) * exp (-κ * Q) +
              (n + 1 : ℝ) ^ 2 / (g : ℝ) +
              huangPolynomialRemainder G H A b g n Q (p Q) d.length +
              (n : ℝ) / (huangSurfaceArea g n * huangTruncationHeight d.length Q)) := by
  exact normal_raw_count_detector G H A B W Dsrc S R b d ε hε hquarter

end WP.V5.Spectral.NormalSourceMean
