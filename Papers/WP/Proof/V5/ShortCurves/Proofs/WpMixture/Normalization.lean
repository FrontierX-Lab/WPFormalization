import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.RandomGeometry.BoltzmannWpMixtureAveraging

/-! All stable closed genera of the actual WP conditional mixture. The closed
fiber uses the shared finite classical κ₁ input; nonempty fibers use the actual
proved numerical positivity and the same geometric volume dictionary. No WP
probability or sampling-normalization law is a new hypothesis. -/

noncomputable section
universe u v
namespace WP.V5.Stage1.ShortWpMixture
open WP WP.External WP.BoltzmannWp MeasureTheory Set
open scoped ENNReal Topology

lemma actual_cusp_volume_positive (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (hg : 2 ≤ g) (n : ℕ) : 0 < cuspVolume G g n := by
  rw [Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]
  by_cases hn : n = 0
  · subst n
    exact ShortTight.volumeModel_closed_pos P g hg
  · exact diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable; omega)

lemma actual_wp_probability (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (hg : 2 ≤ g) (n : ℕ) : IsProbabilityMeasure (wpProbability G g n) := by
  apply wpProbability_isProbabilityMeasure G g n (by unfold Stable; omega)
  intro hz
  have hp := actual_cusp_volume_positive P G g hg n
  simp only [cuspVolume, wpVolume, hz, ENNReal.toReal_zero, lt_self_iff_false] at hp

lemma actual_mixture_probability (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (hg : 2 ≤ g) (x : ℝ) : IsProbabilityMeasure (wpMixture G g x) := by
  let : ∀ n, IsProbabilityMeasure (wpProbability G g n) :=
    fun n => actual_wp_probability P G g hg n
  exact Probability.sigmaMixture_isProbabilityMeasure _ _

lemma actual_coefficient_count_weights (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) (n : ℕ) :
    countPMF P g x n = ENNReal.ofReal (BoltzmannCusp.weight P g x n) := by
  rw [countPMF, Measure.toPMF_apply,
    BoltzmannCusp.extendedLaw_eq_law P g hg (ShortTight.unmarked_origin_pos P g hg)
      x hx (ShortTight.unmarked_cusp_positive P g hg x hx)]
  exact BoltzmannCusp.law_singleton _ _ _ _ _ _ _ _

end WP.V5.Stage1.ShortWpMixture
