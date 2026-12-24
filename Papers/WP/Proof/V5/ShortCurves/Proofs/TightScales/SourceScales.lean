import Papers.WP.Proof.V5.ShortCurves.Proofs.TightScales.ActualOrbit
import Papers.WP.Proof.V5.ShortCurves.Proofs.TightScales.RelativeScale

/-! The complete two-source-scale separating expectation statement on the
actual original curve tuples and normalized WP law. The physical source
formulas are retained, including n=0 in the fixed-cusp branch. -/

noncomputable section
universe u v w z
namespace WP.V5.Stage1.ShortTightScales
open WP WP.External WP.TightConnected WP.TightSeparating MeasureTheory Filter Set
open scoped Topology ENNReal

/-- All original quantifiers of the derivative-saddle and fixed-cusp source
choices. Only genuine orbit integrations, monotonicity and the proved relative
source/density scale comparison are used. -/
theorem tight_separating_source_scales_proved {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u,v,w} G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u,v,w,z} G T H Q)
    (BZ : BuddZonneveldTransform G T) (MI : BuddLionsTightIntegration G T H Q A)
    (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ X, (actualTightSeparatingCount Q A k
        (L / tightParameterScale (inverseY (connectedSaddle g n))) X : ℝ≥0∞)
        ∂wpProbability G g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        (actualTightSeparatingCount Q A k
          (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X : ℝ≥0∞)
          ∂wpProbability G g n) atTop (𝓝 0)) := by
  constructor
  · obtain ⟨S, hS⟩ := saddle_scale_dominates_uniformly
    intro ε hε
    obtain ⟨N, hN⟩ := actual_tight_separating_lintegral_uniform T A BZ MI k (2 * L)
      (by positivity) ε hε
    refine ⟨max (max N S) 3, ?_⟩
    intro g hg n hn
    have hg3 : 3 ≤ g := le_trans (le_max_right _ _) hg
    have hNg : N ≤ g := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hg
    have hSg : S ≤ g := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hg
    have hs := (connectedSaddle_spec g n (by omega) hn).1
    have ha : 0 < tightParameterScale (inverseY (connectedSaddle g n)) :=
      tightParameterScale_pos _ (inverseY_branch _ ⟨hs.1.le, hs.2⟩).1
    have hb : 0 < tightScale ((n : ℝ) / g) := tightScale_pos _ (by positivity)
    have hlength : L / tightParameterScale (inverseY (connectedSaddle g n)) ≤
        (2 * L) / tightScale ((n : ℝ) / g) := by
      apply (div_le_div_iff₀ ha hb).mpr
      have hh := mul_le_mul_of_nonneg_left (hS g hSg n hn) hL
      nlinarith
    exact (actual_separating_lintegral_mono T A MI g k n (by omega) _ _ hlength).trans
      (hN g hNg n)
  · intro n c hc
    have hscale := fixed_reference_scale_dominates n c hc
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ζ hζ
    by_cases hζtop : ζ = ∞
    · exact Eventually.of_forall (fun _ => hζtop.symm ▸ le_top)
    have hζreal : 0 < ζ.toReal := ENNReal.toReal_pos hζ.ne' hζtop
    obtain ⟨N, hN⟩ := actual_tight_separating_lintegral_uniform T A BZ MI k (2 * L)
      (by positivity) ζ.toReal hζreal
    filter_upwards [eventually_ge_atTop (max N 2), hscale] with g hg hdom
    have hg2 : 2 ≤ g := le_trans (le_max_right _ _) hg
    have hNg : N ≤ g := le_trans (le_max_left _ _) hg
    have hb : 0 < tightScale ((n : ℝ) / g) := tightScale_pos _ (by positivity)
    have ha : 0 < tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))) := by
      linarith
    have hlength : L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))) ≤
        (2 * L) / tightScale ((n : ℝ) / g) := by
      apply (div_le_div_iff₀ ha hb).mpr
      have hh := mul_le_mul_of_nonneg_left hdom hL
      nlinarith
    calc
      _ ≤ ∫⁻ X, (actualTightSeparatingCount Q A k
          ((2 * L) / tightScale ((n : ℝ) / g)) X : ℝ≥0∞) ∂wpProbability G g n :=
        actual_separating_lintegral_mono T A MI g k n hg2 _ _ hlength
      _ ≤ ENNReal.ofReal ζ.toReal := hN g hNg n
      _ = ζ := ENNReal.ofReal_toReal hζtop

end WP.V5.Stage1.ShortTightScales
