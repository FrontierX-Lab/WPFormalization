import Papers.WP.Proof.Spectral.Supercritical.ActualRates.PhysicalSpectrumTransfer
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseGapLimit

/-! The spectral gap survival clause of (17.3) on the same WP source. -/
noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.PruningCapScoreComparison
open Filter MeasureTheory
open scoped ENNReal _root_.Topology

/-- The original first-gap law from the exact source (17.2), with the same
single cut-and-piece-gap premise. -/
theorem source_supercritical_gap_survival_of_cut_gap_event
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain}
    (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
    (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g)
    (a C_M : ℝ) (ha : 0 < a) (hC : 0 < C_M)
    (hEvent : SupercriticalCutGapEvent A T AC Cuts W n a C_M)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2)))) := by
  obtain ⟨Q,hQ,hlaw⟩ := source_supercritical_spectral_poisson_of_cut_gap_event A T AC Cuts W hGraph R
    C MI n hn M hM hDensity a C_M ha hC hEvent
  have h := source_gap_survival_of_Ag_spectrum_law W hGraph R n hn Q hQ hlaw t ht
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp h).congr'
  refine Eventually.of_forall (fun g => ?_)
  let _ := wpProbability_isFinite G g (n g)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end WP.V5.Stage1.SupercriticalActualRates
