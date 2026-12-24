import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ActualSourceBVCheegerLower
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningActualFiniteCutM1
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumP1
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeDenseConsequences
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseGapLimit

/-! The full dense spectral conclusion on the common graph,
without a second model of the source spectrum. -/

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
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.PruningScoreLawTransfer
open scoped NNReal ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

/-- Both normalizations, the gap, the BV ratio and the ordered points of the same source. -/
theorem source_dense_persistence_of_graph
    (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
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
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) := by
  have hm1 : SourceFiniteCutM1 A T AC := sourceFiniteCutM1_actual A T AC
  obtain ⟨Q, hQ, hPS⟩ :=
    source_dense_spectral_poisson_from_m1 A T AC Cuts SB W hGraph Reg C MI RG hm1 n hn hw
  have hAg := lawConverges_sourceDenseSpectrumPointAg_of_PS W hGraph Reg n hn Q hPS
  refine ⟨Q, hQ, hPS, hAg, ?_,
    source_dense_BV_ratio_of_finite_cut_m1 T AC Cuts W hGraph Reg C MI RG hm1
      (sourceBVCheegerLowerComparison_actual W) n hn hw Q hQ, ?_⟩
  · intro t ht
    have h := source_dense_gap_survival_of_spectrum_law W hGraph Reg n hn Q hQ hPS t ht
    apply (ENNReal.continuous_ofReal.tendsto _ |>.comp h).congr'
    refine Eventually.of_forall fun g => ?_
    let _ := wpProbability_isFinite G g (n g)
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  · intro r
    have hMeas (g : ℕ) : Measurable (sourceDenseSpectrumPointAg W hGraph Reg g (n g)) :=
      (pointMeasureDilation_continuous_fixed _).measurable.comp
        (sourceDenseSpectrumPoint_measurable W hGraph Reg g (n g))
    exact ⟨source_ordered_real_spectrum_law_of_point_law n hn r _
      (fun g => sourceDenseSpectrumPoint_measurable W hGraph Reg g (n g)) Q hQ hPS,
      source_ordered_real_spectrum_law_of_point_law n hn r _ hMeas Q hQ hAg⟩

end WP.V5.Stage1.SupercriticalActualRates
