import Papers.WP.Proof.HigherOrder.V5JointSourceComplete
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.SourceModelCertificate

set_option maxHeartbeats 1200000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder.Remaining3

/-- The transparent joint-source certificate is actually produced; it is
never an additional premise of the eventual Gaussian/overlap producer. -/
lemma actual_source_model_certificate (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ)
      (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
      SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H := by
  simpa only [SourceModelCertificate] using one_joint_linear_order_finite_model_proved P p hp

end WP.HigherOrder.V5
