import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativeResidualCorollary
import Papers.WP.Proof.External.Classical.ActualCuspCoreDirichletCheeger

/-! Corollary 18.4 with the original all-Dirichlet comparison supplied. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.PruningCapScoreComparison
open WP.Probability WP.RandomGeometry
universe u v w z

/-- The original statement with its Cheeger input proved on the original quotient. -/
theorem source_corollary_18_4_of_native_penalty_actual_dirichlet
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (Slices : ClassicalBorderedSlices W)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4))
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    (∀ L : ℝ, 0 < L → Tendsto
      (fun g => wpProbability G g (n g) (sourceMicroscopicCuspidalEvent W hG g (n g) L))
      atTop (𝓝 0)) ∧
    (FinitePunctureNegativeFormBound W hG → ∀ j : ℕ,
      Tendsto (fun g => wpProbability G g (n g)
        {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X}) atTop (𝓝 0)) ∧
    (∀ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q →
      PersistenceWindow P n →
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPointAg W hG Reg g (n g)) Q id →
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceResidualMicroscopicPoint W hG Reg g (n g)) Q id) :=
  source_corollary_18_4_of_native_penalty A T AC Cuts B W hG Reg C MI RG
    Slices compactCoreDirichletCheeger_actual hb hSmall n hn

end WP.V5.DenseGeometry
