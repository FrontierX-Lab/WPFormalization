import Papers.WP.Proof.Spectral.Huang.Skeleton.Complete.SevenSpecification
import Papers.WP.Proof.Spectral.Huang.Scalar.LiteralPrefactorBudget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace WP.V5.Spectral.LiteralCompleteProof
open WP WP.External Finset Real RawFollowup

lemma retained_exponential_antitone (κ₀ κ : ℝ) (hκ : κ₀ ≤ κ) (g n : ℕ) :
    exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) ≤ exp (-κ₀*(n:ℝ)*((n:ℝ)+1)/(2*g)) := by
  apply exp_le_exp.mpr
  have hq : 0 ≤ (n:ℝ)*((n:ℝ)+1)/(2*g) := by positivity
  have ht := neg_le_neg (mul_le_mul_of_nonneg_right hκ hq)
  convert ht using 1 <;> ring

/-- Ordinary monotone transport of every numbered source clause. The new C
budget is proved from C>=B, never postulated as a paper-result field. -/
theorem numbered_seven_upward (P : PsiTheory) (G : WeilPeterssonGeometry P)
    (B₀ κ₀ : ℝ) (C₀ : ℕ) (B κ : ℝ) (C : ℕ)
    (hB₀ : 2 ≤ B₀) (hBB : B₀ ≤ B) (hκ : κ₀ ≤ κ)
    (hC : 4 ≤ C) (hBC : B ≤ C) (hseven : NumberedSeven P G B₀ κ₀ C₀) :
    NumberedSeven P G B κ C := by
  intro g n h₀ a₀ k R J hst hdomain p Θ hΘ hΘinv
  have hΘold := hΘinv.trans (retained_exponential_antitone κ₀ κ hκ g n)
  obtain ⟨hI,hII,hIII,hIV,hV,hVI,hVII⟩ := hseven g n h₀ a₀ k R J hst hdomain p Θ hΘ hΘold
  have hB : 2 ≤ B := hB₀.trans hBB
  have hB₀n : 0 ≤ B₀ := by linarith
  have hBn : 0 ≤ B := by linarith
  have hΘn : 0 ≤ Θ := by linarith
  have hm : 1 ≤ carrierComplexity h₀ a₀ k := by unfold carrierComplexity;omega
  have hb : p.blocks.card ≤ carrierComplexity h₀ a₀ k+2 :=
    (RawUpper.pattern_blocks_card_le p).trans (by unfold carrierComplexity;omega)
  refine ⟨?_,⟨hII.1,?_⟩,⟨hIII.1,?_⟩,⟨?_,hIV.2⟩,hV,⟨hVI.1,?_,hVI.2.2⟩,?_⟩
  · intro q
    apply (hI q).trans
    gcongr
  · intro d
    apply (hII.2 d).trans
    gcongr
  · apply hIII.2.trans
    gcongr
  · intro hb2
    apply (hIV.1 hb2).trans
    gcongr
  · exact literal_prefactor_budget C B hC hB hBC _ R _ hm hb
  · intro lengths hlengths
    have hΛ : 0 ≤ ∑i,lengths i := sum_nonneg (fun i _=>hlengths i)
    obtain ⟨ha,hb,hc,hd,he⟩ := hVII lengths hlengths
    refine ⟨?_,?_,?_,?_,he⟩
    · intro q
      apply (ha q).trans
      gcongr
    · intro d
      apply (hb d).trans
      gcongr
    · apply hc.trans
      gcongr
    · apply hd.trans
      gcongr

end WP.V5.Spectral.LiteralCompleteProof
