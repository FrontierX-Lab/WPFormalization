import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm
import Papers.WP.Proof.Volumes.IndependentCuspLogarithm
import Papers.WP.Proof.Geometry.Bridge

/-! WP probability and the norm restriction for the primitive trace. -/

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.SharpFirstMoment
open WP.External MeasureTheory DetectorProof

/-- At every positive cusp count, actual volume positivity is already proved
from nonempty marked psi positivity. Thus the source first-moment theorem
needs no extra probability premise or closed-volume positivity input. -/
theorem positive_cusps_probability {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (g n : ℕ) (hs : WP.Stable g n) (hn : 1 ≤ n) :
    IsProbabilityMeasure (wpProbability G g n) := by
  have hvm := WP.diagonal_volume_pos_nonempty_independent P g n hn hs
  have hv : 0 < cuspVolume G g n := by
    rw [WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact hvm
  apply wpProbability_isProbabilityMeasure G g n hs
  intro hz
  simp only [cuspVolume, wpVolume, hz, ENNReal.toReal_zero, lt_self_iff_false] at hv

lemma realPolynomialNorm_le_actual (b : HuangBump) (p : Polynomial ℝ)
    (ha : 1 ≤ huangMultiplierA b) : realPolynomialNorm p ≤ huangPolynomialNorm b p := by
  apply csSup_le
  · exact ⟨|p.eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  · rintro z ⟨x, hx, rfl⟩
    exact (huangPolynomialBound_norm b p (by linarith)).2 x ⟨hx.1, hx.2.trans ha⟩

end WP.V5.Spectral.SharpFirstMoment
