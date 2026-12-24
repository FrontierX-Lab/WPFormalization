import Papers.WP.Proof.Spectral.Dense.CuspPenalty.DenseResidualInitial
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyProbability

/-! Original Corollary 18.4 assembled on one Weil–Petersson source. -/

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

/-- Corollary 18.4 on the original source operator. The first two
clauses use the proved Appendix R comparison and actual WP tail.
The third transfers the original Theorem 18.3 law. -/
theorem source_corollary_18_4_of_native_penalty
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (Slices : ClassicalBorderedSlices W) (hCheeger : CompactCoreDirichletCheegerInput)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1/4))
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
        (fun g => sourceResidualMicroscopicPoint W hG Reg g (n g)) Q id) := by
  have hbExp : b ≤ b * Real.exp 1 := le_mul_of_one_le_right hb.le (Real.one_le_exp (by norm_num))
  have hdeep : 1/(2*Real.sinh (1/4)) < b⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by positivity) hb]
    exact hbExp.trans_lt hSmall
  have hE := (source_native_cusp_zero_proposition_r1 W T RG MI Slices hCheeger hb hSmall).2 n hn
  have hExclusion (L : ℝ) (_hL : 0 < L) :=
    source_dense_microscopic_cuspidal_exclusion_of_scaled W hG b hdeep n hn L hE
  refine ⟨hExclusion,?_,?_⟩
  · intro hGNY j
    exact source_dense_initial_residuality_of_cuspidal_exclusion A T AC Cuts B W hG Reg
      C MI hGNY n hn hExclusion j
  · intro Q _ _ hTotal
    exact lawConverges_source_residual_microscopic_of_total W hG Reg n hn Q hExclusion hTotal

end WP.V5.DenseGeometry
