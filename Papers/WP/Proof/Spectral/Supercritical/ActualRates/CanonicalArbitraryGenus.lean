import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CanonicalGapLaw
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.GenusReindex
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.IntensityIdentity
import Papers.WP.Proof.Probability.PoissonLawUniqueness

/-! The full arbitrary genus/cusp regime for the canonical §17 readout. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter MeasureTheory WP WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.AmbientSpectral
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.External.HyperbolicPacking WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointCuts
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped NNReal ENNReal _root_.Topology

/-- For any sequences in the original regime, the actual A_g-scaled closed
operator spectrum has the law (17.2) and the void probability in (17.3).
The explicit paper dependency remains finite-cut M.1. -/
theorem source_native_supercritical_spectral_and_survival_arbitrary_genus_of_finite_cut_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W)
    (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (gs ns : ℕ → ℕ) (hRegime : SupercriticalRegime gs ns) :
    (∃ hν : IsFiniteMeasureOnCompacts supercriticalIntensity,
      letI := hν
      ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLawAllFinite ℝ≥0 supercriticalIntensity Q ∧
        LawConverges (fun i => wpProbability G (gs i) (ns i))
          (fun i => nativeSourceSpectrumPointAg W hGraph S R (gs i) (ns i)) Q id) ∧
    ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) * sourceActualGap W hGraph (gs i) (ns i) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2)))) := by
  obtain ⟨hgs,hfast,M,hM,hbound⟩ := hRegime
  have hIndexed := source_native_supercritical_spectral_and_survival_of_finite_cut_m1
    A T AC Cuts W hGraph S R C MI RG hm1
  obtain ⟨⟨Q,hQ,_⟩,_⟩ := hIndexed id supercritical_linear_cusps_fast 1 one_pos
    (Eventually.of_forall fun g => by simp only [id_eq, one_mul, le_refl])
  have hν : IsFiniteMeasureOnCompacts supercriticalIntensity := by
    rw [supercriticalIntensity_eq_quadraticLengthIntensity]
    infer_instance
  let _ := hν
  refine ⟨⟨hν,Q,?_,?_⟩,?_⟩
  · have hAll (ν : Measure ℝ≥0) [IsFiniteMeasureOnCompacts ν]
        (he : ν = quadraticLengthIntensity) : IsPoissonPointProcessLawAllFinite ℝ≥0 ν Q := by
      subst ν
      exact (poissonPointProcessLaw_allFinite_iff_relCompact ℝ≥0 quadraticLengthIntensity Q).mpr hQ
    exact hAll supercriticalIntensity supercriticalIntensity_eq_quadraticLengthIntensity
  · intro φ
    let f := fun g n => ∫ X : G.Moduli g n (fun _ => 0),
      φ (nativeSourceSpectrumPointAg W hGraph S R g n X) ∂wpProbability G g n
    refine supercritical_genus_reindex f
      (∫ ξ : PointMeasure ℝ≥0, φ (id ξ) ∂(Q : Measure (PointMeasure ℝ≥0)))
      ?_ gs ns hgs hfast M hM hbound
    intro n hn M' hM' hbound'
    obtain ⟨⟨Q',hQ',hQ'law⟩,_⟩ := hIndexed n hn M' hM' hbound'
    have hEquality := poissonPointProcessLaw_unique quadraticLengthIntensity Q' Q hQ' hQ
    subst Q'
    exact hQ'law φ
  · intro t ht
    exact supercritical_genus_reindex
      (fun g n => wpProbability G g n
        {X | t < supercriticalScale P g n * sourceActualGap W hGraph g n X})
      (ENNReal.ofReal (Real.exp (-t^2)))
      (fun n hn M' hM' hbound' => (hIndexed n hn M' hM' hbound').2 t ht)
      gs ns hgs hfast M hM hbound

end WP.V5.Stage1.SupercriticalActualRates
