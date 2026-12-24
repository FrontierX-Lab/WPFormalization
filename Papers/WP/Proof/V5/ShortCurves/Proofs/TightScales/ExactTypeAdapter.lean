import Papers.WP.Proof.V5.ShortCurves.Proofs.TightScales.SourceScales
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions

/-! Exact original full public type, with no new expectation or law premise. -/
noncomputable section
universe u v w z
namespace WP.V5.Stage1.ShortTightScales
open WP.External MeasureTheory Filter Set
open scoped Topology ENNReal

theorem tight_separating_source_scales_exactTypeAdapter {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u,v,w} G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u,v,w,z} G T H Q)
    (BZ : BuddZonneveldTransform G T) (MI : BuddLionsTightIntegration G T H Q A)
    (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ X, (WP.TightSeparating.actualTightSeparatingCount Q A k
        (L / WP.tightParameterScale (WP.inverseY (WP.TightConnected.connectedSaddle g n))) X : ℝ≥0∞)
        ∂wpProbability G g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        (WP.TightSeparating.actualTightSeparatingCount Q A k
          (L / WP.tightParameterScale (WP.inverseY (c / (2 * (g : ℝ) - 2)))) X : ℝ≥0∞)
          ∂wpProbability G g n) atTop (𝓝 0)) := by
  exact tight_separating_source_scales_proved T A BZ MI k L hL

end WP.V5.Stage1.ShortTightScales
