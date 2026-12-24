import Papers.WP.Proof.HigherOrder.V5SameSourceAnalyticOverlap
import Papers.WP.Proof.HigherOrder.V5SwitchingErrorBudget

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The two actual source regimes close on the literal glued family, with one
factorial, the original linear window and the original entropy absorption. -/
lemma same_source_final_lattice_bound (P : PsiTheory) (p : ℕ) (Ω U ΩP : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (Ctilde Cn Bn cp CR DR cR Hfinal : ℝ)
    (A : ℕ → ℂ → ℂ)
    (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H)
    (hgauss : GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR)
    (hcpκ : cp < κ/2) (hcpsmall : 2*cp < 1)
    (hentropy : 2*cp*Real.log (Real.exp 1/(2*cp)) < a)
    (hH : H ≤ Hfinal) (hHcp : 1/cp ≤ Hfinal)
    (hCoverP : ∀ Y ∈ Icc (0:ℝ) (densityY (2*νstar)),(Y:ℂ) ∈ ΩP)
    (hAP : ∀ n z,z ∈ ΩP → A n z=originExtractedCoefficientFamily P p S Bc L Z n z)
    (hAG : ∀ n z,z ∈ D.domain → A n z=gaussianExtractedCandidate L D n z) :
    ∀ g k K : ℕ,Stable g p → Hfinal ≤ (complexity g p:ℝ) →
      (K:ℝ) ≤ cp*(complexity g p:ℝ) →
      let h : ℝ := complexity g p
      let Y := densityY (2*(k:ℝ)/h)
      ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k:ℂ)-
        ∑ n ∈ Finset.range (K+1),A n Y/(h:ℂ)^n‖ ≤
        (Cpo+C+2*Cn)*(1+Bpo+Bn)^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
  have hcert0 := hcert
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  rcases hgauss with ⟨g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25⟩
  intro g k K hs hg hK
  let h : ℝ := complexity g p
  let Y : ℝ := densityY (2*(k:ℝ)/h)
  have hgH : H ≤ h := hH.trans hg
  have hgcp : 1/cp ≤ h := hHcp.trans hg
  have hh : 0 < h := zero_lt_one.trans (h39.trans_le hgH)
  have hCn : 0 ≤ Cn := zero_le_one.trans g02
  have hBn : 0 ≤ Bn := zero_le_one.trans g03
  have hC : 0 ≤ C := zero_le_one.trans h38
  have hCf : 0 ≤ Cpo+C+2*Cn := by positivity
  have hBf : 1 ≤ 1+Bpo+Bn := by linarith
  have hNcap : ((K+1:ℕ):ℝ) ≤ 2*cp*h := by
    have ht := (div_le_iff₀ g04).mp hgcp
    push_cast
    change (K:ℝ) ≤ cp*h at hK
    nlinarith only [ht,hK]
  have hExp := (switching_residual_absorption cp a (1+Bpo+Bn) g04 hcpsmall hentropy hBf
    h hh (K+1) (Nat.succ_le_succ (Nat.zero_le K)) hNcap).2.2
  change ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k:ℂ)-
    ∑ n ∈ Finset.range (K+1),A n Y/(h:ℂ)^n‖ ≤ _
  by_cases hlow : (k:ℝ)/h ≤ νstar
  · have hP := (source_poisson_lattice_error P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H cp
      hcert0 g04 hcpκ hcpsmall g k hs hgH hgcp hlow).2 K hK
    have hYP : (Y:ℂ) ∈ ΩP := by
      have hy := densityY_spec (2*(k:ℝ)/h) (by positivity)
      apply hCoverP Y
      refine ⟨hy.1.1,?_⟩
      exact chain_densityY_strictMonoOn.monotoneOn (by change 0 ≤ 2*(k:ℝ)/h;positivity)
        (by change 0 ≤ 2*νstar;positivity) (by
          rw [show 2*(k:ℝ)/h=2*((k:ℝ)/h) by ring]
          linarith only [hlow])
    have hsum : (∑ n ∈ Finset.range (K+1),A n Y/(h:ℂ)^n)=
        ∑ n ∈ Finset.range (K+1),originExtractedCoefficientFamily P p S Bc L Z n Y/(h:ℂ)^n := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [hAP n Y hYP]
    rw [hsum]
    exact switching_error_budget _ Cpo Bpo C (Cpo+C+2*Cn) (1+Bpo+Bn) h a (K+1)
      h20.le h21.le hC hCf (by linarith) (by linarith) hh hP hExp
  · have hlarge : νstar/2 ≤ (k:ℝ)/h := by linarith only [h14,not_le.mp hlow]
    have hk : 1 ≤ k := by
      by_contra hn
      have hk0 : k=0 := by omega
      subst k
      simp only [Nat.cast_zero,zero_div] at hlow
      exact hlow h14.le
    have hYg := gaussian_actual_lattice_segment g p k νstar h14 hh hlarge
    have hYD : (Y:ℂ) ∈ D.domain := D.covers_segment Y ⟨hYg.1,hYg.2.le⟩
    have hGa := (g25 g k hs hgH hk hlarge).2.2 K hK
    have hsum : (∑ n ∈ Finset.range (K+1),A n Y/(h:ℂ)^n)=
        ∑ n ∈ Finset.range (K+1),gaussianExtractedCandidate L D n Y/(h:ℂ)^n := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [hAG n Y hYD]
    rw [hsum]
    exact switching_error_budget _ Cn Bn Cn (Cpo+C+2*Cn) (1+Bpo+Bn) h a (K+1)
      hCn hBn hCn hCf (by linarith) (by linarith) hh hGa hExp

end WP.HigherOrder.V5
