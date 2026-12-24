import Papers.WP.Proof.HigherOrder.V5ActualSourceGaussianConclusions

/-! Complete Gaussian coordinates on the same actual finite source. The joint
Poisson switching overlap is provided by the separate joint statement. -/
noncomputable section
namespace WP.V5.Task2.HigherOrder.Remaining3
open Set WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
theorem gaussian_coordinates_complete (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
    ∃ (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (Ctilde Cn Bn cp CR DR cR : ℝ),
      SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H ∧
      0 < cp ∧ cp < κ/2 ∧ cp ≤ cR*νstar/2 ∧ 2*cp < 1 ∧
      2*cp*Real.log (Real.exp 1/(2*cp)) < a ∧
      GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR := by
  exact WP.HigherOrder.V5.actual_source_gaussian_conclusions P p hp

end WP.V5.Task2.HigherOrder.Remaining3
