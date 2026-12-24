import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.MarkedGamma.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.Nonstar.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.TightScales.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.WpMixture.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.Proofs.ZeroDensity.ExactTypeAdapter
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions
import Papers.WP.Proof.V5.ShortCurves.Stage1.ExactTypeAdapter
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingVolumeSum
import Papers.WP.Proof.RandomGeometry.GeneralPlanarRemainderFiberSums
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarIntegralAsymptotics
import Papers.WP.Proof.RandomGeometry.BoltzmannWpMixtureDefinitions
import Papers.WP.Proof.RandomGeometry.BoltzmannWpMixtureWeights
import Papers.WP.Proof.Tight.ConnectedOriginal
import Papers.WP.Proof.Tight.SeparatingActualExpectation
import Papers.WP.Proof.Tight.SeparatingPrefactor

/-! Exact scalar and geometric statement components missing from the public
proper specializations. These are temporary theorem initializations only. -/
noncomputable section
universe u v w z
namespace WP.V5.Task2.ShortCurves
open WP.External MeasureTheory Filter Set
open scoped _root_.Topology BigOperators Classical ENNReal

/-- Both exact coefficient identities in Appendix H.2. The numerator is an
arbitrary analytic nonnegative generating function, as in the source; the
parent is the actual Phi_g. The undifferentiated branch includes n=0. -/
theorem tight_coefficient_identities (P : WP.PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 WP.xCritical))
    (hc : ∀ j, 0 ≤ WP.realCoeff f j ∧ (WP.coeff f j).im = 0)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) WP.xCritical) (hfx : 0 < (f (x : ℂ)).re) :
    (∀ n : ℕ, 1 ≤ n →
      WP.realCoeff f n / WP.realCoeff (WP.Phi P g) n =
        ((n : ℝ) / x) * ((f (x : ℂ)).re / WP.markedF P g 1 x) *
          (tiltedCoefficientMass f n x /
            tiltedCoefficientMass (iteratedDeriv 1 (WP.Phi P g)) (n - 1) x)) ∧
    (∀ n : ℕ,
      WP.realCoeff f n / WP.realCoeff (WP.Phi P g) n =
        ((f (x : ℂ)).re / WP.markedF P g 0 x) *
          (tiltedCoefficientMass f n x / tiltedCoefficientMass (WP.Phi P g) n x)) := by
  exact WP.V5.Stage1.ShortTight.tight_coefficient_identities_exactTypeAdapter P g hg f hf hc x hx hfx

/-- The full FS3 coefficient/tilt identity, its original saddle prefactor
bound and the uniform C/g estimate, with all cusp allocations and both
positive child genera retained. Constants in successive inequalities may
change, as in the source's repeated C notation. -/
theorem separating_volume_sum_full (P : WP.PsiTheory) :
    (∀ g n : ℕ, 2 ≤ g →
      WP.RandomGeometry.primitiveSeparatingVolumeSum P g n =
        (2 * Real.pi ^ 2)⁻¹ *
          (WP.realCoeff (WP.RandomGeometry.primitiveSeparatingSeries P g) n /
            WP.realCoeff (WP.Phi P g) n)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ G₀ : ℕ,
      ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
        WP.RandomGeometry.primitiveSeparatingVolumeSum P g n ≤ C₂ / g ∧
        (2 ≤ n →
          let x := WP.RandomGeometry.primitiveSaddleX g n
          let Y := WP.inverseY x
          let B := (n : ℝ) * WP.a Y * WP.r Y ^ 2 / (x * (g : ℝ) ^ 2)
          WP.RandomGeometry.primitiveSeparatingVolumeSum P g n =
            ((n : ℝ) / ((2 * Real.pi ^ 2) * x)) *
              ((WP.RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re /
                WP.markedF P g 1 x) *
              (tiltedCoefficientMass (WP.RandomGeometry.primitiveSeparatingSeries P g) n x /
                tiltedCoefficientMass (iteratedDeriv 1 (WP.Phi P g)) (n - 1) x) ∧
          WP.RandomGeometry.primitiveSeparatingVolumeSum P g n ≤ C₁ * B ∧
          C₁ * B ≤ C₂ / g)) := by
  exact WP.V5.Stage1.ShortFS3.separating_volume_sum_full_exactTypeAdapter P

/-- The full topology-uniform two-sided Gamma bound includes p=0,g>=2;
constants are chosen for a fixed p before every stable genus and Y. -/
theorem marked_gamma_all_stable (P : WP.PsiTheory) (p : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ, WP.Stable g p →
      ∀ Y ∈ Ico (0 : ℝ) WP.y₀,
        c * markedGammaScale g p Y ≤ WP.markedF P g p (WP.XR Y) ∧
        WP.markedF P g p (WP.XR Y) ≤ C * markedGammaScale g p Y := by
  exact WP.V5.Stage1.ShortMarkedGamma.marked_gamma_all_stable_exactTypeAdapter P p

/-- The actual WP-mixture probability generating function in the unmarked
stable range g>=2, including zero cusp weight. It uses the same surface
mixture, not a separately specified cusp-count law. -/
theorem boltzmann_wp_probability_generating_function
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (hg : 2 ≤ g) (μ : ℝ) (hμ : μ ∈ Ico (0 : ℝ) WP.BoltzmannWp.muCritical)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    (∫ X, z ^ X.1 ∂WP.BoltzmannWp.wpMixture G g (WP.BoltzmannWp.parameter μ)) =
      WP.markedF P g 0 (WP.BoltzmannWp.parameter μ * z) /
        WP.markedF P g 0 (WP.BoltzmannWp.parameter μ) := by
  exact WP.V5.Stage1.ShortWpMixture.boltzmann_wp_probability_generating_function_exactTypeAdapter G g hg μ hμ z hz

/-- Original source alpha_x choices for the actual separating tight tuple
count. The derivative-saddle estimate is uniform over every n>=2. The second
clause retains the fixed-n c/(2g-2) branch, including n=0. -/
theorem tight_separating_source_scales {P : WP.PsiTheory}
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
  exact WP.V5.Stage1.ShortTightScales.tight_separating_source_scales_exactTypeAdapter T A BZ MI k L hL

/-- The individual nonstar-cut estimate in PC7, before summing the finitely
many fixed-type trees. Both the literal density power and its uniform n^-1
bound are retained; the cusp sequence is chosen after the common constants. -/
theorem nonstar_cut_explicit_rate
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (r : ℕ) (k : Fin r → ℕ) (hk : ∀ i, 2 ≤ k i)
    (lo hi : Fin r → ℝ) (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i ≤ hi i) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop →
      ∀ᶠ g : ℕ in atTop, ∀ hg : 2 ≤ g,
        ∀ o : WP.RandomGeometry.GeneralPlanarRemainderOrbit T g (n g) r k,
          let a := WP.RandomGeometry.generalPlanarOrbitCusps T (by omega : 1 ≤ g) o.val
          let d := WP.RandomGeometry.generalPlanarOrbitDegree T (by omega : 1 ≤ g) o.val
          let x := WP.RandomGeometry.primitiveSaddleX g (n g)
          let B := (n g : ℝ) ^ ((d : ℤ) - (r : ℤ)) * x ^ (a - d - r)
          WP.RandomGeometry.generalPlanarRemainderMomentTerm T o
            (WP.RandomGeometry.generalPlanarStarScaledWindows r
              (WP.RandomGeometry.primitivePlanarEffectiveScale g (n g)) lo hi) ≤ C₁ * B ∧
          C₁ * B ≤ C₂ / (n g : ℝ) := by
  exact WP.V5.Stage1.ShortNonstar.nonstar_cut_explicit_rate_exactTypeAdapter T MI r k hk lo hi hlo hhi

/-- The exact uniform zero-density cusp-ratio input from MZ. The cusp index
j ranges over the entire interval up to n(g), including zero; no increasing
cusp-count assumption or full G1 expansion is inserted. -/
theorem mz_zero_density_uniform_cusp_ratio
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / g) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℕ in atTop, ∀ j : ℕ, j ≤ n g →
      |cuspVolume G g (j + 1) / (8 * Real.pi ^ 2 * g * cuspVolume G g j) - 1| ≤ ε := by
  exact WP.V5.Stage1.ShortZeroDensity.mz_zero_density_uniform_cusp_ratio_exactTypeAdapter G n hn

end WP.V5.Task2.ShortCurves
