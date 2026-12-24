import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ConditionalCheegerEndpoints
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningActualFiniteCutM1

/-! Original spectral comparisons with the source finite-cut theorem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter Set MeasureTheory WP WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.AmbientSpectral
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.External.HyperbolicPacking WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointCuts
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.Spectral.RelativeGeodesic WP.V5.EndpointWaists WP.V5.DenseCapCount
open WP.V5.Local.BorderedSource WP.V5.DenseShifts
open scoped NNReal ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

/-- Both original gap conclusions in (17.3), from the original finite-cut theorem. -/
theorem source_supercritical_gap_and_BV_ratio_of_actual_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hLower : SourceBVCheegerLowerComparison W)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) * sourceActualGap W hGraph (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      SourceBVCheegerRatioConverges W hGraph gs ns :=
  source_supercritical_gap_and_BV_ratio_of_finite_cut_m1
    T AC Cuts W hGraph Reg S R C MI RG (sourceFiniteCutM1_actual A T AC)
    hLower gs ns hRegime

/-- The original supercritical spectrum, gap and sparse normalization from the original finite-cut theorem. -/
theorem source_native_supercritical_spectrum_of_actual_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hLower : SourceBVCheegerLowerComparison W)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∃ hν : IsFiniteMeasureOnCompacts supercriticalIntensity,
      letI := hν
      ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLawAllFinite ℝ≥0 supercriticalIntensity Q ∧
        LawConverges (fun i => wpProbability G (gs i) (ns i))
          (fun i => sourceDenseSpectrumPointAg W hGraph Reg (gs i) (ns i)) Q id) ∧
    (∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) * sourceActualGap W hGraph (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
    SourceBVCheegerRatioConverges W hGraph gs ns ∧
    (Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 0) →
      Tendsto (fun i => supercriticalScale P (gs i) (ns i) /
        (Real.pi * (ns i : ℝ) / (2 * Real.sqrt (2 * (gs i : ℝ))))) atTop (𝓝 1)) :=
  source_native_supercritical_spectrum_of_finite_cut_m1
    T AC Cuts W hGraph Reg S R C MI RG (sourceFiniteCutM1_actual A T AC)
    hLower gs ns hRegime

/-- The original joint first-cap comparison from the original finite-cut theorem. -/
theorem source_dense_gap_and_BV_cheeger_match_first_cap_of_actual_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hLower : SourceBVCheegerLowerComparison W)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | let cap := (orderedPoint (originalCapScorePoint H X univ) 0).toReal
        δ < max |(physicalP * denseS P g (n g)) * sourceActualGap W hGraph g (n g) X - cap|
          |(2 * Real.pi * denseS P g (n g)) * (sourceActualBVCheeger W g (n g) X).toReal - cap|})
      atTop (𝓝 0) :=
  source_dense_gap_and_BV_cheeger_match_first_cap_of_finite_cut_m1
    T AC Cuts W hGraph Reg C MI RG (sourceFiniteCutM1_actual A T AC)
    hLower n hn hw Q hQ δ hδ

/-- The original dense limit at both scales from the original finite-cut theorem. -/
theorem source_native_dense_persistence_of_actual_m1
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (Slices : ClassicalBorderedSlices W) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (hLower : SourceBVCheegerLowerComparison W)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPoint W hGraph Reg g (n g)) Q id ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPointAg W hGraph Reg g (n g)) Q id ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun g => wpProbability G g (n g)
          {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      SourceBVCheegerRatioConverges W hGraph id n ∧
      ∀ r : ℕ,
        LawConverges (fun g => wpProbability G g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (sourceDenseSpectrumPoint W hGraph Reg g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) ∧
        LawConverges (fun g => wpProbability G g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (sourceDenseSpectrumPointAg W hGraph Reg g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) :=
  source_native_dense_persistence_of_finite_cut_m1
    T AC Cuts W hGraph Reg S R Slices C MI RG (sourceFiniteCutM1_actual A T AC)
    hLower n hn hw

end WP.V5.Stage1.SupercriticalActualRates
