import Papers.WP.Proof.Spectral.Huang.Volumes.RetainedThetaVolume
import Papers.WP.Proof.Spectral.Huang.Mean.CorrectionObjects

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External WP.V5.Stage1.RetainedTheta MeasureTheory

/-- Actual positive WP normalization for all cusp counts at large genus,
proved from the retained exponential volume lower bound already available.
No positive-volume admission or extra probability premise is added later. -/
theorem eventually_all_cusps_probability {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ g0 : ℕ,2≤g0 ∧ ∀ g : ℕ,g0≤g → ∀ n : ℕ,
      IsProbabilityMeasure (wpProbability G g n) := by
  obtain ⟨β,κ,hβ,_hκ,g0,hg0,h⟩ := cuspVolume_retained_exponential P G
  refine ⟨g0,hg0,?_⟩
  intro g hg n
  have hgp : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hv : 0<cuspVolume G g n := by
    apply lt_of_lt_of_le _ (h g hg n)
    exact mul_pos (div_pos (by positivity) (Real.sqrt_pos.mpr hgp)) (Real.exp_pos _)
  apply wpProbability_isProbabilityMeasure G g n (by unfold WP.Stable;omega)
  intro hz
  simp only [cuspVolume,wpVolume,hz,ENNReal.toReal_zero,lt_self_iff_false] at hv

end WP.V5.Spectral.CriticalMeanProof
