import Papers.WP.Proof.Volumes.OriginFourierPrefactors
import Papers.WP.Proof.Analysis.PoissonPhasePrefactor

noncomputable section
namespace WP.Analysis.V5
open Set

lemma actual_extractionQ_positive (g p k : ℕ) (hh : 0 < (complexity g p:ℝ)) :
    0 < extractionQ g p k := by
  have hs : Stable g p := by
    have hn : 0 < complexity g p := by exact_mod_cast hh
    unfold Stable complexity at *
    omega
  by_cases hk : k = 0
  · subst k
    rw [WP.Analysis.extractionQ_zero_exact]
    exact div_pos (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩) Real.pi_pos
  let ν : ℝ := (k:ℝ)/(complexity g p:ℝ)
  have hν : 0 < ν := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hh
  have hphys := WP.Analysis.physicalDensitySaddle_spec ν hν
  apply WP.Analysis.extractionQ_pos_at_positive_saddle g p k hs
    (XR (densityY (2*ν))) hh (by omega) hphys.1
  rw [hphys.2]
  dsimp only [ν]
  field_simp

end WP.Analysis.V5
