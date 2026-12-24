import Papers.WP.Proof.RandomGeometry.V5Dense.MovingCapFailure
import Papers.WP.Proof.RandomGeometry.V5Dense.MovingCapScales
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.MovingCapRanges
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.MovingCapSubcubic
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.MovingCapSpectrum
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativeResidualPersistenceActualM1

/-! All three conclusions of Corollary 18.4. Small cap scores handle the subcubic
range. For each positive cubic threshold the moving band supplies disjoint
spectral trials and a vanishing unscaled cusp-zero error. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.RandomGeometry WP.Probability WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.DenseCuspZero WP.V5.Local.BorderedSource WP.V5.DenseScales
open WP.V5.Stage1.PruningCapScoreComparison
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)

include Cuts Reg in
/-- The first fixed number of positive levels are residual with probability
tending to one along every dense sequence. -/
theorem source_dense_initial_residuality_actual
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (Slices : ClassicalBorderedSlices W)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4))
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X}) atTop (𝓝 0) := by
  refine dense_probability_of_two_ranges
    (fun g m => wpProbability G g m {X | ¬ sourceResidualInitialLevels A T AC B W hG g m j X})
    ?_ ?_ n hn
  · intro m hm hsub
    exact source_subcubic_initial_residuality_actual A T AC Cuts B W hG Reg
      C MI RG Slices hb hSmall m hm hsub j
  · intro m hm θ hθ hHigh
    obtain ⟨K, L, hK, hL, hLp, hε, hμ, hN, hTail⟩ := moving_cap_scales m hm θ hθ hHigh
    exact source_initial_residuality_of_moving_caps A T AC Cuts B W hG Reg
      C MI RG Slices hb hSmall m hm j K L hK hL hLp hTail
      (moving_cap_failure T MI C m hm K L hK hL hLp hε hμ hN (j + 1))

/-- Corollary 18.4 for the actual source and all dense growth. Only the
Poisson assertion uses the persistence window. -/
theorem source_corollary_18_4_actual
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
    (∀ j : ℕ,
      Tendsto (fun g => wpProbability G g (n g)
        {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X}) atTop (𝓝 0)) ∧
    (PersistenceWindow P n →
      ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
        LawConverges (fun g => wpProbability G g (n g))
          (fun g => sourceResidualMicroscopicPoint W hG Reg g (n g)) Q id) := by
  have h := source_corollary_18_4_actual_dirichlet_m1 A T AC Cuts B W hG Reg
    C MI RG Slices hb hSmall n hn
  exact ⟨h.1, source_dense_initial_residuality_actual A T AC Cuts B W hG Reg
    C MI RG Slices hb hSmall n hn, h.2.2⟩

end WP.V5.DenseGeometry
