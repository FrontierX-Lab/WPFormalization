import Papers.WP.Proof.V5.ShortCurves.Proofs.WpMixture.ProbabilityGenerating
import Papers.WP.Proof.V5.ShortCurves.Proofs.WpMixture.GeometricWeights
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions

/-! The unchanged full actual-WP-mixture public target. -/
noncomputable section
universe u v
namespace WP.V5.Stage1.ShortWpMixture
open WP.External MeasureTheory Filter Set
open scoped Topology ENNReal

theorem boltzmann_wp_probability_generating_function_exactTypeAdapter
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (hg : 2 ≤ g) (μ : ℝ) (hμ : μ ∈ Ico (0 : ℝ) WP.BoltzmannWp.muCritical)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    (∫ X, z ^ X.1 ∂WP.BoltzmannWp.wpMixture G g (WP.BoltzmannWp.parameter μ)) =
      WP.markedF P g 0 (WP.BoltzmannWp.parameter μ * z) /
        WP.markedF P g 0 (WP.BoltzmannWp.parameter μ) := by
  exact boltzmann_wp_probability_generating_function_proved G g hg μ hμ z hz

end WP.V5.Stage1.ShortWpMixture
