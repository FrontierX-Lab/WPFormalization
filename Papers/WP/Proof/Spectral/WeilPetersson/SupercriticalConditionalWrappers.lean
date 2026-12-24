import Papers.WP.Proof.Spectral.WeilPetersson.ActualOrbitRestriction
import Papers.WP.Proof.Geometry.ActualFullCollarOnWP
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ArbitraryGenus
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ConditionalCheegerEndpoints
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ActualSourceBVCheegerLower
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningActualFiniteCutM1

/-! The supercritical point process and both gap limits on the original labelled source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory Filter
open scoped ENNReal NNReal _root_.Topology
open WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.SupercriticalActualRates WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointCuts
open WP.V5.Stage1.CollarLifted

universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}

/-- v5:eq:super-PPP. Actual A_g, full positive subquarter multiplicity, native
vague topology, and actual PPP intensity 2t dt. -/
theorem supercriticalPPP
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (R : SpectralClassicalRegularity W hG)
    (T : MulticurveTopology.{u, v, w, z} G H) (_AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T hc)
    (_Ends : LabelledCutEndCompatibility W T Cuts) (_MI : MirzakhaniIntegration G H T) :
    ∃ hν : IsFiniteMeasureOnCompacts supercriticalIntensity,
      ∀ (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)),
        SupercriticalRegime g n → EventualActualNoncompact W g n hs →
        letI := hν
        ∃ Q : ProbabilityMeasure (WP.Probability.PointMeasure ℝ≥0),
          WP.Probability.IsPoissonPointProcessLawAllFinite _ supercriticalIntensity Q ∧
          WP.Probability.LawConverges (literalSequence W hG g n hs).sourceMeasure
            (sourceScaledPoint B (literalSequence W hG g n hs)
              (sequenceScaledCertificates W hG R g n hs)) Q id := by
  have hν : IsFiniteMeasureOnCompacts supercriticalIntensity := by
    rw [supercriticalIntensity_eq_quadraticLengthIntensity]
    infer_instance
  refine ⟨hν, ?_⟩
  intro g n hs hRegime _
  obtain ⟨⟨_, Q, hQ, hLaw⟩, _⟩ :=
    source_supercritical_spectral_and_survival_arbitrary_genus_of_finite_cut_m1
      A T _AC Cuts W hG R (actual_collar_geometry A T _AC) _MI
      (actualOrbitRestriction W T _AC Cuts _Ends)
      (sourceFiniteCutM1_actual A T _AC) g n hs hRegime
  exact ⟨Q, hQ, hLaw⟩

/-- v5:eq:super-gap, BOTH survival and G/h_BV convergence in probability.
The Cheeger normal premise concerns the same fixed quotient and its smooth
identification; it contains no G/h comparison or limit. -/
theorem supercriticalGap
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (_R : SpectralClassicalRegularity W hG) (C : CheegerClassicalRegularity W)
    (T : MulticurveTopology.{u, v, w, z} G H) (_AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T hc)
    (_Ends : LabelledCutEndCompatibility W T Cuts) (_MI : MirzakhaniIntegration G H T) :
    ∀ (g n : ℕ → ℕ) (hs : ∀ i, WP.Stable (g i) (n i)),
      SupercriticalRegime g n → EventualActualNoncompact W g n hs →
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun i => (literalSequence W hG g n hs).sourceMeasure i
          {X | t < WP.V5.DenseGeometry.supercriticalScale P (g i) (n i) *
            (literalSequence W hG g n hs).gap i X})
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-(t ^ 2)))))) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun i => (literalSequence W hG g n hs).sourceMeasure i
          {X | ε < |(literalSequence W hG g n hs).gap i X /
            sourceCheeger B (literalSequence W hG g n hs)
              (sequenceCheegerFinite W hG C g n hs) i X - 1 / Real.pi|})
          atTop (𝓝 0)) := by
  intro g n hs hRegime _
  have hCol := actual_collar_geometry A T _AC
  let RG := actualOrbitRestriction W T _AC Cuts _Ends
  have hm : SourceFiniteCutM1 A T _AC := sourceFiniteCutM1_actual A T _AC
  refine ⟨(source_supercritical_spectral_and_survival_arbitrary_genus_of_finite_cut_m1
    A T _AC Cuts W hG _R hCol _MI RG hm g n hs hRegime).2, ?_⟩
  intro ε hε
  have h := source_supercritical_BV_ratio_of_finite_cut_m1 T _AC Cuts W hG _R hCol
    _MI RG hm (sourceBVCheegerLowerComparison_actual W) g n hRegime ε hε
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [sourceActualGap, sourceActualBVCheeger, dite_eq_left (hs i)]
  rfl

end WP.V5.Task2.CriticalMoving.Wrappers
