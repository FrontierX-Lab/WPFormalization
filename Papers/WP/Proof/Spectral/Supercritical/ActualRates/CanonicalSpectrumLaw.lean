import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CutGapFromM1
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeSpectrumPoint

/-! The original §17 law for the complete positive subquarter list of the
closed operator, without a choice of spectral sectors. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter MeasureTheory WP WP.External WP.Probability
open WP.V5.DenseGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.External.ShortActualCutRealizationGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.RandomGeometry WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.EndpointCuts WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.Task2.CriticalMoving.Wrappers
open scoped NNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
  (hGraph : SourceGraphCertificates W) (S : SpectralGeometry H)
  (R : AmbientSpectralRealization A S)

/-- Formula (17.2), conditional on the same-surface event and Neumann bounds
of (17.5). The points count the full eigenspaces of the closed operator. -/
theorem source_native_supercritical_spectral_poisson_of_cut_gap_event
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g)
    (a C_M : ℝ) (ha : 0 < a) (hC : 0 < C_M)
    (hEvent : SupercriticalCutGapEvent A T AC Cuts W n a C_M) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => nativeSourceSpectrumPointAg W hGraph S R g (n g)) Q id := by
  exact source_supercritical_spectral_poisson_of_cut_gap_event_of_readout
    A T AC Cuts W hGraph C MI n hn M hM hDensity (nativeSourceSpectrumPointAg W hGraph S R)
    (fun g k hg hk X hs => native_source_spectrum_point_Ag_toMeasure W hGraph S R g k hg hk hs X)
    (native_source_spectrum_point_Ag_measurable W hGraph S R) a C_M ha hC hEvent

include Cuts in
/-- Formula (17.2) on the actual source, with the paper's finite-cut
M.1 result as the only remaining explicit upstream paper statement. -/
theorem source_native_supercritical_spectral_poisson_of_finite_cut_m1
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => nativeSourceSpectrumPointAg W hGraph S R g (n g)) Q id := by
  obtain ⟨a, C_M, ha, hC, hEvent⟩ :=
    supercritical_cut_gap_event_of_finite_cut_m1 A T AC Cuts W C MI RG hm1 n hn M hM hDensity
  exact source_native_supercritical_spectral_poisson_of_cut_gap_event A T AC Cuts W hGraph S R
    C MI n hn M hM hDensity a C_M ha hC hEvent

end WP.V5.Stage1.SupercriticalActualRates
