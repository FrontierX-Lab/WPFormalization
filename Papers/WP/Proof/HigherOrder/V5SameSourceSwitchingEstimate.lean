import Papers.WP.Proof.HigherOrder.V5SourcePoissonLatticeError
import Papers.WP.Proof.HigherOrder.V5SwitchingCoefficientDifference

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The actual source-lattice induction estimate, with constants chosen before
genus and cusp index and only strictly lower coefficient equalities consumed. -/
lemma same_source_switching_estimate (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (Ctilde Cn Bn cp CR DR cR : ℝ)
    (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H)
    (hgauss : GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR)
    (hcpκ : cp < κ/2) (hcpsmall : 2*cp < 1) (j : ℕ)
    (hLower : ∀ i < j,∀ Y ∈ Icc (densityY νstar) (densityY (2*νstar)),
      originExtractedCoefficientFamily P p S Bc L Z i Y=gaussianExtractedCandidate L D i Y) :
    ∃ Cj Hj : ℝ,0 < Cj ∧ H ≤ Hj ∧ ∀ g k : ℕ,Stable g p →
      Hj ≤ (complexity g p:ℝ) → νstar/2 ≤ (k:ℝ)/(complexity g p:ℝ) →
      (k:ℝ)/(complexity g p:ℝ) ≤ νstar →
      let Y := densityY (2*(k:ℝ)/(complexity g p:ℝ))
      ‖originExtractedCoefficientFamily P p S Bc L Z j Y-gaussianExtractedCandidate L D j Y‖ ≤
        Cj/(complexity g p:ℝ) := by
  have hcert0 := hcert
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  rcases hgauss with ⟨g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25⟩
  let F : ℝ := (Cpo*Bpo^(j+1)+Cn*Bn^(j+1))*((j+1).factorial:ℝ)
  let E : ℝ := C+Cn
  let Cj : ℝ := F+E*(a⁻¹)^(j+1)*((j+1).factorial:ℝ)
  let Hj : ℝ := max H (max (1/cp) (max ((j:ℝ)/cp) (2/νstar)))
  have hCn : 0 < Cn := zero_lt_one.trans_le g02
  have hBn : 0 < Bn := zero_lt_one.trans_le g03
  have hC : 0 < C := zero_lt_one.trans_le h38
  have hCj : 0 < Cj := by dsimp only [Cj,F,E];positivity
  refine ⟨Cj,Hj,hCj,le_max_left _ _,?_⟩
  intro g k hs hg hlow hhigh
  let h : ℝ := complexity g p
  let Y : ℝ := densityY (2*(k:ℝ)/h)
  change νstar/2 ≤ (k:ℝ)/h at hlow
  change (k:ℝ)/h ≤ νstar at hhigh
  have hH : H ≤ h := (le_max_left _ _).trans hg
  have hHcp : 1/cp ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hHj : (j:ℝ)/cp ≤ h :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have hHν : 2/νstar ≤ h :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hg
  have hh : 0 < h := zero_lt_one.trans (h39.trans_le hH)
  have hj : (j:ℝ) ≤ cp*h := by
    have ht := (div_le_iff₀ g04).mp hHj
    nlinarith only [ht]
  have hk : 1 ≤ k := by
    have ht := (le_div_iff₀ hh).mp hlow
    have hνh := (div_le_iff₀ h14).mp hHν
    have hkr : (1:ℝ) ≤ (k:ℝ) := by nlinarith only [ht,hνh]
    exact_mod_cast hkr
  have hYl := gaussian_actual_lattice_segment g p k νstar h14 hh hlow
  have hYu : Y ≤ densityY (2*νstar) :=
    chain_densityY_strictMonoOn.monotoneOn (by change 0 ≤ 2*(k:ℝ)/h;positivity) (by change 0 ≤ 2*νstar;positivity)
      (by change 2*(k:ℝ)/h ≤ 2*νstar
          rw [show 2*(k:ℝ)/h=2*((k:ℝ)/h) by ring]
          linarith only [hhigh])
  have hY : Y ∈ Icc (densityY νstar) (densityY (2*νstar)) := ⟨hYl.1,hYu⟩
  have hP := (source_poisson_lattice_error P p Ω U L S Bc Yc xν Qν Z
    Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H cp
    hcert0 g04 hcpκ hcpsmall g k hs hH hHcp hhigh).2 j hj
  have hGa := (g25 g k hs hH hk hlow).2.2 j hj
  have hDiff := switching_coefficient_difference
    (WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k:ℂ))
    (fun i=>originExtractedCoefficientFamily P p S Bc L Z i Y)
    (fun i=>gaussianExtractedCandidate L D i Y) j h a F E hh h34
    (by dsimp only [E];positivity) (fun i hi=>hLower i hi Y hY) (by
      calc
        _ ≤ (Cpo*Bpo^(j+1)*((j+1).factorial:ℝ)/h^(j+1)+C*Real.exp (-a*h))+
            (Cn*Bn^(j+1)*((j+1).factorial:ℝ)/h^(j+1)+Cn*Real.exp (-a*h)) := add_le_add hP hGa
        _ = _ := by dsimp only [F,E];ring)
  exact hDiff

end WP.HigherOrder.V5
