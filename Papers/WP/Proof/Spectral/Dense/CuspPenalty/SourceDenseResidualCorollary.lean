import Papers.WP.Proof.Spectral.Dense.CuspPenalty.DenseResidualInitial

/-! Original Corollary 18.4 assembled on one Weil–Petersson source. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.PruningCapScoreComparison
open WP.Probability WP.RandomGeometry
universe u v w z

/-- Each clause of Corollary 18.4 uses the original source operator and
original A scaling. The second clause uses the classical GNY form bound.
The third clause uses the total point-process law from Theorem 18.3 under
its original persistence condition. The outstanding (R.2) stays explicit. -/
theorem source_corollary_18_4_of_r2
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hdeep : 1/(2*Real.sinh (1/4)) < b⁻¹)
    (hR2 : ∀ g n : ℕ, 2 ≤ g → ∀ (hs : Stable g n) (X : G.Moduli g n (fun _ => 0)),
      ENNReal.ofReal (c*min 1 ((markedGeodesicPenaltyInfimum T (b/2) X)^2)) ≤
        eta (Γ := (sourceLift W g n hs X).group) ((W.typeData g n hs).sourceCusps X).atlas b)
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
  have hExclusion := source_dense_microscopic_cuspidal_exclusion_of_r2 W T hG
    RG MI hb hc hdeep hR2 n hn
  refine ⟨hExclusion,?_,?_⟩
  · intro hGNY j
    exact source_dense_initial_residuality_of_r2 A T AC Cuts B W hG Reg C MI RG
      hGNY hb hc hdeep hR2 n hn j
  · intro Q _ _ hTotal
    exact lawConverges_source_residual_microscopic_of_total W hG Reg n hn Q hExclusion hTotal

end WP.V5.DenseGeometry
