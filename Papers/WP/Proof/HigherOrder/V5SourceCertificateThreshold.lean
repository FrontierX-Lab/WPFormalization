import Papers.WP.Proof.HigherOrder.V5JointGaussianSmallCutoffSource

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Raising the common source threshold preserves the ENTIRE exact source
certificate, with every actual function, cutoff and constant otherwise fixed. -/
lemma source_certificate_enlarge_threshold (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ)
    (Hnew : ℝ) (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H) (hHH : H ≤ Hnew) :
    SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C Hnew := by
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  refine ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39.trans_le hHH,h40,h41,h42,?_⟩
  intro g hs hg
  exact hG g hs (hHH.trans hg)

lemma source_certificate_positive_scalars (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ)
    (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H) :
    0 < νstar ∧ 0 < η ∧ 0 < τ ∧ 0 < a0 ∧ 0 < a ∧ a ≤ a0 ∧
      0 < c ∧ 0 < cPhase ∧ 1 ≤ C ∧ 1 < H ∧ 0 < κ ∧ κ ≤ cFE ∧ κ*Bfe < 1/2 ∧ 0 < cFE := by
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  exact ⟨h14,h30,h32,h33,h34,h35,h36,h37,h38,h39,h04,h05,h06,h03⟩

end WP.HigherOrder.V5
