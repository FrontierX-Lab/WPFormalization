import Papers.WP.Proof.Spectral.Huang.Skeleton.Complete.AppendedSeparatingProducer
import Papers.WP.Proof.Spectral.Huang.Skeleton.Complete.SevenConstantTransfer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace WP.V5.Spectral.LiteralCompleteProof
open WP WP.External Finset Real RawFollowup

/-- Monotone transport of every printed separating clause, including all
actual boundary sums. No comparison or asymptotic result is added as input. -/
theorem appended_separating_upward (P : PsiTheory) (G : WeilPeterssonGeometry P)
    (B₀ κ₀ B κ : ℝ) (hB₀ : 2 ≤ B₀) (hBB : B₀ ≤ B) (hκ : κ₀ ≤ κ)
    (hsep : AppendedSeparating P G B₀ κ₀) : AppendedSeparating P G B κ := by
  intro g n r J hr hd Θ hΘ hΘinv
  have hΘold := hΘinv.trans (retained_exponential_antitone κ₀ κ hκ g n)
  obtain ⟨ha,hb,hc,hd₁,he,hf,hg,hh,hi⟩ := hsep g n r J hr hd Θ hΘ hΘold
  have hB₀n : 0 ≤ B₀ := by linarith
  have hBn : 0 ≤ B := by linarith
  have hΘn : 0 ≤ Θ := by linarith
  refine ⟨?_,?_,hc,?_,?_,hf,hg,hh,?_⟩
  · intro q
    apply (ha q).trans
    gcongr
  · intro d hd1
    apply (hb d hd1).trans
    gcongr
  · apply hd₁.trans
    gcongr
  · apply he.trans
    gcongr
  · intro x hx
    obtain ⟨hpoint,hfixed,hnear,hdeep⟩ := hi x hx
    refine ⟨?_,?_,?_,?_⟩
    · intro q
      apply (hpoint q).trans
      gcongr
    · intro d hd1
      apply (hfixed d hd1).trans
      gcongr
    · apply hnear.trans
      gcongr
    · apply hdeep.trans
      gcongr

end WP.V5.Spectral.LiteralCompleteProof
