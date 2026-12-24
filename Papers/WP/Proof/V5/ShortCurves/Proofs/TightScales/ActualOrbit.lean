import Papers.WP.Proof.Tight.SeparatingActualExpectation

/-! Equality and monotonicity for the actual ordered separating-curve tuple
statistic on the original moduli and normalized WP measure. These follow from
the actual index equivalence and the proved tight orbit integration formula. -/

noncomputable section
universe u v w z
namespace WP.V5.Stage1.ShortTightScales
open WP WP.External WP.TightSeparating MeasureTheory Set
open scoped Topology ENNReal

lemma actual_separating_lintegral_eq_orbit {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u,v,w} G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u,v,w,z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A)
    (g k n : ℕ) (hg : 2 ≤ g) (ell : ℝ) :
    (∫⁻ X, (actualTightSeparatingCount Q A k ell X : ℝ≥0∞)
      ∂wpProbability G g n) = separatingOrbitIntegral T A g k n ell := by
  have hs : Stable g n := by unfold Stable; omega
  have mp := tightPrefixWpProbability_measurePreserving G g n hs
  have he := mp.lintegral_comp_emb (tightCuspMeasurableEquiv G g n).measurableEmbedding
    (fun X => (actualTightSeparatingCount Q A k ell X : ℝ≥0∞))
  simp only [actualTightSeparatingCount, MeasurableEquiv.symm_apply_apply] at he
  exact he.symm.trans (separating_count_integral_eq_orbit T A MI g k n
    (by unfold Stable; omega) ell)

lemma actual_separating_lintegral_mono {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u,v,w} G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u,v,w,z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A)
    (g k n : ℕ) (hg : 2 ≤ g) (a b : ℝ) (hab : a ≤ b) :
    (∫⁻ X, (actualTightSeparatingCount Q A k a X : ℝ≥0∞) ∂wpProbability G g n) ≤
      ∫⁻ X, (actualTightSeparatingCount Q A k b X : ℝ≥0∞) ∂wpProbability G g n := by
  rw [actual_separating_lintegral_eq_orbit T A MI g k n hg a,
    actual_separating_lintegral_eq_orbit T A MI g k n hg b]
  exact separatingOrbitIntegral_mono T A g k n a b hab

end WP.V5.Stage1.ShortTightScales
