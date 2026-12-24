import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating
import Papers.WP.Proof.External.HyperbolicCurveGeometry

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open WP.External MeasureTheory

lemma actual_cusp_volume_positive (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hs : Stable g n) (hn : 1≤n) : 0<cuspVolume G g n := by
  rw [Geometry.cuspVolume_eq_volumeModel P G g n hs]
  have hp := normalized_pos_valid_nonempty P g (List.replicate n 0)
    (by simpa using hn) (by simpa using hs) (by simp) 0 ⟨le_rfl,y₀_pos.le⟩
  rw [volumeModel,mixedBracket_eq_scaled_normalized_zero]
  simp only [List.length_replicate]
  exact mul_pos (by positivity) hp

lemma actual_cusp_mass_positive_finite (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hs : Stable g n) (hn : 1≤n) :
    0<cuspVolume G g n ∧ G.wpMeasure g n (fun _ => 0) Set.univ≠⊤ := by
  exact ⟨actual_cusp_volume_positive P G g n hs hn,G.finite_volume g n (fun _ => 0) hs (by simp)⟩

lemma actual_wp_probability (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hs : Stable g n) (hn : 1≤n) : IsProbabilityMeasure (wpProbability G g n) := by
  apply wpProbability_isProbabilityMeasure G g n hs
  intro hz
  have hp := actual_cusp_volume_positive P G g n hs hn
  simp [cuspVolume,wpVolume,hz] at hp

end WP.V5.CoefficientsVolume
