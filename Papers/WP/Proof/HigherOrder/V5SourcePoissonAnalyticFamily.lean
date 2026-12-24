import Papers.WP.Proof.HigherOrder.V5ActualSwitchingUniqueness

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma source_poisson_analytic_family (P : PsiTheory) (p : ℕ) (Ω U ΩP : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Z : ℂ × ℂ → ℂ) (ν0 Cpo Bpo : ℝ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hMap : ∀ z ∈ ΩP,X z ∈ U ∧ ‖originPoissonParameter S z‖ < ν0)
    (hAna : ∀ j,AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient
      (fun s=>originPoissonAmplitude P p s Bc L Z) j) (Metric.ball 0 ν0))
    (hBound : ∀ j ν,‖ν‖ < ν0 → ‖normalizedPoissonFamilyCoefficient
      (fun s=>originPoissonAmplitude P p s Bc L Z) j ν‖ ≤ Cpo*Bpo^j*(j.factorial:ℝ)) :
    (∀ j,AnalyticOnNhd ℂ (originExtractedCoefficientFamily P p S Bc L Z j) ΩP) ∧
    ∀ j z,z ∈ ΩP → ‖originExtractedCoefficientFamily P p S Bc L Z j z‖ ≤ Cpo*Bpo^j*(j.factorial:ℝ) := by
  constructor
  · intro j z hz
    exact (hAna j _ (by simpa only [Metric.mem_ball,dist_zero_right] using (hMap z hz).2)).comp
      (f:=originPoissonParameter S) (x:=z) (source_origin_parameter_analytic p Ω U S Bc Yc hsource z (hMap z hz).1)
  · intro j z hz
    exact hBound j _ (hMap z hz).2

/-- Closed-interval switching equality obtained from the actual integer-lattice
induction, for this given source certificate and its Gaussian coordinates. -/
lemma same_source_switching_closed (P : PsiTheory) (p : ℕ) (Ω U ΩP : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (Ctilde Cn Bn cp CR DR cR : ℝ)
    (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H)
    (hgauss : GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR)
    (hcpκ : cp < κ/2) (hcpsmall : 2*cp < 1)
    (hcoverP : ∀ Y ∈ Icc (0:ℝ) (densityY (2*νstar)),(Y:ℂ) ∈ ΩP)
    (hMap : ∀ z ∈ ΩP,X z ∈ U ∧ ‖originPoissonParameter S z‖ < ν0) :
    ∀ j Y,Y ∈ Icc (densityY νstar) (densityY (2*νstar)) →
      originExtractedCoefficientFamily P p S Bc L Z j Y=gaussianExtractedCandidate L D j Y := by
  have hcert0 := hcert
  have hgauss0 := hgauss
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  rcases hgauss with ⟨g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25⟩
  have hOrigin := (source_poisson_analytic_family P p Ω U ΩP L S Bc Yc Z ν0 Cpo Bpo h02 hMap h27 h28).1
  have hlo := densityY_spec νstar h14.le
  have hhi := densityY_spec (2*νstar) (by positivity)
  apply actual_switching_uniqueness p νstar H h14
    (fun j Y=>originExtractedCoefficientFamily P p S Bc L Z j Y)
    (fun j Y=>gaussianExtractedCandidate L D j Y)
  · intro j Y hY
    exact ((hOrigin j _ (hcoverP Y ⟨hlo.1.1.trans hY.1,hY.2⟩)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · intro j Y hY
    exact (((g11 j).2 _ (D.covers_segment Y ⟨hY.1,hY.2.trans hhi.1.2.le⟩)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · intro j hLower
    exact same_source_switching_estimate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H D Ctilde Cn Bn cp CR DR cR
      hcert0 hgauss0 hcpκ hcpsmall j hLower

end WP.HigherOrder.V5
