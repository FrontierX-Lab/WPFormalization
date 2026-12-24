import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CanonicalSpectrumLaw

/-! Same-surface spectral count comparison for the original §17 scaling. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter MeasureTheory WP WP.External WP.Probability
open WP.V5.DenseGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.External.ShortActualCutRealizationGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.EndpointCuts
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.SupercriticalPlanarScore WP.RandomGeometry
open WP.V5.Stage1.PruningScoreLawTransfer
open scoped NNReal _root_.Topology

/-- The actual closed positive spectral prefix and the original physical
score prefix are compared jointly on the same WP samples, including the
zero endpoint. The paper's finite-cut M.1 is the explicit gap input. -/
theorem source_native_supercritical_prefix_sandwich_of_finite_cut_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (S : SpectralGeometry H)
    (R : AmbientSpectralRealization A S)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    MultiplicativePrefixSandwich (fun g => wpProbability G g (n g))
      (fun g => nativeSourceSpectrumPointAg W hGraph S R g (n g))
      (fun _ X => originalSupercriticalScorePoint H X) := by
  obtain ⟨a,C_M,ha,hC,hEvent⟩ :=
    supercritical_cut_gap_event_of_finite_cut_m1 A T AC Cuts W C MI RG hm1 n hn M hM hDensity
  exact original_supercritical_prefix_sandwich_of_cut_gap_event_of_readout A T AC Cuts W hGraph C MI
    n hn M hM hDensity (nativeSourceSpectrumPointAg W hGraph S R)
    (fun g k hg hk X hs => native_source_spectrum_point_Ag_toMeasure W hGraph S R g k hg hk hs X)
    a C_M ha hC hEvent

end WP.V5.Stage1.SupercriticalActualRates
