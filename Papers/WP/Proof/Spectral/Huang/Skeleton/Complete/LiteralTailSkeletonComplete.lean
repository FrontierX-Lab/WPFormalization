import Papers.WP.Proof.Spectral.Huang.Skeleton.Complete.SeparatingConstantTransfer
import Papers.WP.Proof.Spectral.Huang.Envelope.AllGenusEnvelope
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace WP.V5.Spectral.LiteralCompleteProof
open WP WP.External Finset Real

/-- A common source family together with an actual lower-envelope witness
for exactly that kappa. All choices precede every source parameter. -/
theorem tail_skeleton_with_actual_envelope (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ (B κ : ℝ) (C : ℕ) (β : ℝ), 2 ≤ B ∧ 0 < κ ∧ 4 ≤ C ∧ 0 < β ∧
      (∀ g : ℕ, 2 ≤ g → ∀ n : ℕ,
        β*(4*Real.pi^2)^(2*g+n-3)*((2*g+n-3).factorial:ℝ)/sqrt (g:ℝ)*
          exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) ≤ cuspVolume G g n) ∧
      NumberedSeven P G B κ C ∧ AppendedSeparating P G B κ := by
  obtain ⟨B₁,κ₁,C₁,hB₁,hκ₁,hC₁,hseven⟩ := numbered_seven_exists P G
  obtain ⟨B₂,κ₂,hB₂,hκ₂,hsep⟩ := appended_separating_exists P G
  obtain ⟨β,κv,hβ,hκv,hvolume⟩ := EnvelopeProof.volumeModel_full_lower P
  let B : ℝ := max B₁ B₂
  let κ : ℝ := max (max κ₁ κ₂) κv
  obtain ⟨N,hN⟩ := exists_nat_ge B
  let C : ℕ := max 4 N
  have hB : 2 ≤ B := hB₁.trans (le_max_left _ _)
  have hκ : 0 < κ := hκv.trans_le (le_max_right _ _)
  have hC : 4 ≤ C := le_max_left _ _
  have hBC : B ≤ (C:ℝ) := hN.trans (by exact_mod_cast le_max_right 4 N)
  have hκ₁κ : κ₁ ≤ κ := (le_max_left _ _).trans (le_max_left _ _)
  have hκ₂κ : κ₂ ≤ κ := (le_max_right _ _).trans (le_max_left _ _)
  have hκvκ : κv ≤ κ := le_max_right _ _
  refine ⟨B,κ,C,β,hB,hκ,hC,hβ,?_,?_,?_⟩
  · intro g hg n
    calc
      _ ≤ β*(4*Real.pi^2)^(2*g+n-3)*((2*g+n-3).factorial:ℝ)/sqrt (g:ℝ)*
          exp (-κv*(n:ℝ)*((n:ℝ)+1)/(2*g)) :=
        mul_le_mul_of_nonneg_left (retained_exponential_antitone κv κ hκvκ g n) (by positivity)
      _ ≤ volumeModel P g n := hvolume g hg n
      _ = _ := (Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)).symm
  · exact numbered_seven_upward P G B₁ κ₁ C₁ B κ C hB₁ (le_max_left _ _) hκ₁κ hC hBC hseven
  · exact appended_separating_upward P G B₂ κ₂ B κ hB₂ (le_max_right _ _) hκ₂κ hsep

/-- Entire source Lemma J.4: all seven numbered clauses and the entire
appended separating paragraph, with the SAME B/kappa/C. Only P,G are inputs. -/
theorem huang_tail_skeleton_complete (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ (B κ : ℝ) (C : ℕ), 2 ≤ B ∧ 0 < κ ∧ 4 ≤ C ∧
      NumberedSeven P G B κ C ∧ AppendedSeparating P G B κ := by
  obtain ⟨B,κ,C,β,hB,hκ,hC,hβ,hvolume,hseven,hsep⟩ := tail_skeleton_with_actual_envelope P G
  exact ⟨B,κ,C,hB,hκ,hC,hseven,hsep⟩

end WP.V5.Spectral.LiteralCompleteProof
