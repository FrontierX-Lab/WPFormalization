import Papers.WP.Proof.Volumes.SmallCuspUpper
import Papers.WP.Proof.Volumes.VolumeContraction

/-! The global Shen--Wu volume upper estimate, obtained by genuine KdV
contraction to at most three cusps and the independent fixed-cusp estimate. -/
noncomputable section
namespace WP

/-- Exact original stable range, including both complexity-one types. -/
theorem shenWu_volume_upper_proof (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, Stable a b →
      volumeModel P a b ≤
        C * (4 * Real.pi ^ 2) ^ (complexity a b - 1) *
          Real.Gamma (complexity a b) / Real.sqrt (complexity a b) := by
  obtain ⟨C,hC,hbound⟩ := small_cusps_uniform_scale_upper_proved P
  refine ⟨C,hC,?_⟩
  intro a b hs
  obtain ⟨a',b',hb',hs',hc',hv⟩ := exists_volume_contraction_small_cusps P a b hs
  calc
    volumeModel P a b ≤ volumeModel P a' b' := hv
    _ ≤ C*criticalVolumeScale a' b' := hbound a' b' hb' hs'
    _ = _ := by unfold criticalVolumeScale; rw [hc']; ring

end WP
