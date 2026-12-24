import Papers.WP.Proof.HigherOrder.V5AnalyticSwitchingGluing

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Actual source switching, analytic identity and literal union gluing.
The auxiliary canonical extension is used to prove physical identification;
the output family itself glues the prescribed Poisson and Gaussian formulas. -/
lemma same_source_analytic_overlap (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (Ctilde Cn Bn cp CR DR cR : ℝ)
    (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H)
    (hgauss : GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR)
    (hcpκ : cp < κ/2) (hcpsmall : 2*cp < 1) :
    ∃ (ΩP ΩA : Set ℂ) (A : ℕ → ℂ → ℂ),
      IsOpen ΩP ∧ Convex ℝ ΩP ∧ ΩP ⊆ Ω ∧
      (∀ Y ∈ Icc (0:ℝ) (densityY (2*νstar)),(Y:ℂ) ∈ ΩP) ∧
      (∀ z ∈ ΩP,X z ∈ U ∧ ‖originPoissonParameter S z‖ < ν0) ∧
      ΩA=ΩP ∪ D.domain ∧ IsOpen ΩA ∧
      (∀ Y ∈ Icc (0:ℝ) y₀,(Y:ℂ) ∈ ΩA) ∧
      (∀ n,AnalyticOnNhd ℂ (A n) ΩA) ∧
      (∀ n z,z ∈ ΩA → ‖A n z‖ ≤ (Cpo+Cn)*(1+Bpo+Bn)^n*(n.factorial:ℝ)) ∧
      (∀ n z,z ∈ ΩP → A n z=originExtractedCoefficientFamily P p S Bc L Z n z) ∧
      (∀ n z,z ∈ D.domain → A n z=gaussianExtractedCandidate L D n z) ∧
      (∀ n z,z ∈ ΩP ∩ D.domain → originExtractedCoefficientFamily P p S Bc L Z n z=gaussianExtractedCandidate L D n z) ∧
      (∀ n Y,Y ∈ Icc (0:ℝ) y₀ → A n Y=(extractedCoefficient P p n Y:ℂ)) ∧
      (∀ n,ContinuousOn (extractedCoefficient P p n) (Icc (0:ℝ) y₀)) ∧
      (∀ Y ∈ Icc (0:ℝ) (densityY (2*νstar)),originPoissonParameter S Y=(density Y/2:ℂ)) ∧
      (∀ n Y,Y ∈ Icc (densityY νstar) (densityY (2*νstar)) →
        originExtractedCoefficientFamily P p S Bc L Z n Y=gaussianExtractedCandidate L D n Y) ∧
      (∀ n Y,Y ∈ Ioo (0:ℝ) (densityY (2*νstar)) →
        originExtractedCoefficientFamily P p S Bc L Z n Y=(rawExtractedCoefficient P p n Y:ℂ)) := by
  have hcert0 := hcert
  have hgauss0 := hgauss
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  rcases hgauss with ⟨g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25⟩
  obtain ⟨Ca,Ba,ca,Ha,_hCa,_hBa,_hca,_hHa,hExt,_hZero,_hError,_hOpt⟩ := actual_canonical_expansion P p hp
  obtain ⟨V,AC,hVo,hVcover,hAC,hACtrace,_hACbound⟩ := hExt
  obtain ⟨ΩP,hPo,hPc,hPΩ,hPV,hPcover,hPmap,hPreal⟩ := source_poisson_overlap_domain_inside
    p Ω U V S Bc Yc ν0 νstar h01.1 h01.2.1 h02 h14 h15 hVo hVcover
  have hF := source_poisson_analytic_family P p Ω U ΩP L S Bc Yc Z ν0 Cpo Bpo h02 hPmap h27 h28
  have hSwitch := same_source_switching_closed P p Ω U ΩP L S Bc Yc xν Qν Z
    Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H D Ctilde Cn Bn cp CR DR cR
    hcert0 hgauss0 hcpκ hcpsmall hPcover hPmap
  have hlo := densityY_spec νstar h14.le
  have hhi := densityY_spec (2*νstar) (by positivity)
  have hlt : densityY νstar < densityY (2*νstar) :=
    chain_densityY_strictMonoOn h14.le (by change 0 ≤ 2*νstar;positivity) (by linarith)
  have hGtrace (n : ℕ) (Y : ℝ) (hY : Y ∈ Icc (densityY νstar) y₀) :
      gaussianExtractedCandidate L D n Y=(extractedCoefficient P p n Y:ℂ) := by
    have hYp : 0 < Y := (gaussian_positive_density_parameter νstar h14).trans_le hY.1
    by_cases hc : Y=y₀
    · subst Y
      rw [g24]
      simp only [extractedCoefficient,ite_eq_right y₀_pos.ne',ite_true]
    · rw [(g22 n Y ⟨hY.1,lt_of_le_of_ne hY.2 hc⟩).2]
      simp only [extractedCoefficient,ite_eq_right hYp.ne',ite_eq_right hc]
  have hCompat (n : ℕ) : EqOn (originExtractedCoefficientFamily P p S Bc L Z n)
      (gaussianExtractedCandidate L D n) (ΩP ∩ D.domain) := by
    apply analytic_identity_of_real_interval _ _ _ (densityY νstar) (densityY (2*νstar)) hlt
      (hPc.inter D.domain_convex)
    · intro Y hY
      exact ⟨hPcover Y ⟨hlo.1.1.trans hY.1.le,hY.2.le⟩,
        D.covers_segment Y ⟨hY.1.le,hY.2.le.trans hhi.1.2.le⟩⟩
    · exact (hF.1 n).mono inter_subset_left
    · exact ((g11 n).2).mono inter_subset_right
    · intro Y hY
      exact hSwitch n Y ⟨hY.1.le,hY.2.le⟩
  have hCanonical (n : ℕ) : EqOn (originExtractedCoefficientFamily P p S Bc L Z n) (AC n) ΩP := by
    apply analytic_identity_of_real_interval _ _ _ (densityY νstar) (densityY (2*νstar)) hlt hPc
    · intro Y hY
      exact hPcover Y ⟨hlo.1.1.trans hY.1.le,hY.2.le⟩
    · exact hF.1 n
    · exact (hAC n).mono hPV
    · intro Y hY
      exact (hSwitch n Y ⟨hY.1.le,hY.2.le⟩).trans
        ((hGtrace n Y ⟨hY.1.le,hY.2.le.trans hhi.1.2.le⟩).trans
          (hACtrace n Y ⟨hlo.1.1.trans hY.1.le,hY.2.le.trans hhi.1.2.le⟩).symm)
  let A := switchingGluedFamily ΩP (originExtractedCoefficientFamily P p S Bc L Z) (gaussianExtractedCandidate L D)
  have hGlue := switching_glued_family ΩP D.domain _ _ hPo D.domain_open hF.1 (fun n=>(g11 n).2) hCompat
  have hCover : ∀ Y ∈ Icc (0:ℝ) y₀,(Y:ℂ) ∈ ΩP ∪ D.domain := by
    intro Y hY
    by_cases hle : Y ≤ densityY (2*νstar)
    · exact Or.inl (hPcover Y ⟨hY.1,hle⟩)
    · exact Or.inr (D.covers_segment Y ⟨hlt.le.trans (not_le.mp hle).le,hY.2⟩)
  refine ⟨ΩP,ΩP ∪ D.domain,A,hPo,hPc,hPΩ,hPcover,hPmap,rfl,hPo.union D.domain_open,hCover,
    hGlue.1,?_,hGlue.2.1,hGlue.2.2,hCompat,?_,?_,hPreal,hSwitch,?_⟩
  · intro n z hz
    dsimp only [A]
    have hCn : 0 ≤ Cn := zero_le_one.trans g02
    have hBn : 0 ≤ Bn := zero_le_one.trans g03
    have hbase : 0 ≤ Cpo+Cn := by positivity
    rcases hz with hz | hz
    · rw [hGlue.2.1 n z hz]
      exact (hF.2 n z hz).trans (by
        simpa only [one_pow,div_one] using gaussian_factorial_majorant_mono Cpo Bpo
          (Cpo+Cn) (1+Bpo+Bn) 1 n h21.le hbase (by linarith) (by linarith) zero_lt_one)
    · rw [hGlue.2.2 n z hz]
      exact (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (g12 n z hz)).trans (by
        simpa only [one_pow,div_one] using gaussian_factorial_majorant_mono Cn Bn
          (Cpo+Cn) (1+Bpo+Bn) 1 n hBn hbase (by linarith) (by linarith) zero_lt_one)
  · intro n Y hY
    by_cases hYP : (Y:ℂ) ∈ ΩP
    · exact (hGlue.2.1 n Y hYP).trans ((hCanonical n hYP).trans (hACtrace n Y hY))
    · have hYD : (Y:ℂ) ∈ D.domain := (hCover Y hY).resolve_left hYP
      have hYlo : densityY νstar ≤ Y := by
        by_contra hn
        exact hYP (hPcover Y ⟨hY.1,(not_le.mp hn).le.trans hlt.le⟩)
      exact (hGlue.2.2 n Y hYD).trans (hGtrace n Y ⟨hYlo,hY.2⟩)
  · intro n
    have hc : ContinuousOn (fun Y:ℝ=>(AC n (Y:ℂ)).re) (Icc (0:ℝ) y₀) := by
      intro Y hY
      exact (Complex.continuous_re.continuousAt.comp
        ((hAC n _ (hVcover Y hY)).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    apply hc.congr
    intro Y hY
    simpa only [Complex.ofReal_re] using (congrArg Complex.re (hACtrace n Y hY)).symm
  · intro n Y hY
    have hYy : Y < y₀ := hY.2.trans hhi.1.2
    have hYP := hPcover Y ⟨hY.1.le,hY.2.le⟩
    exact (hCanonical n hYP).trans ((hACtrace n Y ⟨hY.1.le,hYy.le⟩).trans (by
      simp only [extractedCoefficient,ite_eq_right hY.1.ne',ite_eq_right hYy.ne]))

end WP.HigherOrder.V5
