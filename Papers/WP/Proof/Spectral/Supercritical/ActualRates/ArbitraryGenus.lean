import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CutGapFromM1
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.GenusReindex
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.IntensityIdentity
import Papers.WP.Proof.Probability.PoissonLawUniqueness

/-! The literal source variables and arbitrary indexing of §17. The source
spectral law and its survival consequence retain the finite-cut M.1 premise. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.EndpointCuts
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.PruningCapScoreComparison
open WP.Probability WP.V5.Stage1.ActualPointProcessMatching
open scoped ENNReal NNReal _root_.Topology

set_option maxHeartbeats 2000000 in
/-- Equations (17.2) and the survival clause of (17.3) on their original
observables, for every cofinal genus sequence in the stated regime.
The M.1 premise is the only remaining paper-new use in this reduction. -/
theorem source_supercritical_spectral_and_survival_arbitrary_genus_of_finite_cut_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hRegime : SupercriticalRegime gs ns) :
    (∃ hν : IsFiniteMeasureOnCompacts supercriticalIntensity,
      letI := hν
      ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLawAllFinite ℝ≥0 supercriticalIntensity Q ∧
        LawConverges (literalSequence W hGraph gs ns hs).sourceMeasure
          (sourceScaledPoint SB (literalSequence W hGraph gs ns hs)
            (sequenceScaledCertificates W hGraph R gs ns hs)) Q id) ∧
    ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => (literalSequence W hGraph gs ns hs).sourceMeasure i
        {X | t < supercriticalScale P (gs i) (ns i) *
          (literalSequence W hGraph gs ns hs).gap i X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2)))) := by
  obtain ⟨hgs,hfast,M,hM,hbound⟩ := hRegime
  have hIndexed := source_supercritical_spectral_and_survival_of_finite_cut_m1
    A T AC Cuts W hGraph R C MI RG hm1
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
    have hns : Tendsto ns atTop atTop := by
      refine tendsto_atTop.2 (fun k => ?_)
      filter_upwards [hfast.eventually_ge_atTop (k : ℝ), hgs.eventually_ge_atTop 1]
        with i hki hgi
      have hgR : (1 : ℝ) ≤ gs i := by exact_mod_cast hgi
      have hsqrt : (1 : ℝ) ≤ Real.sqrt (gs i) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hgR
      have hprod := (le_div_iff₀ (zero_lt_one.trans_le hsqrt)).mp hki
      exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hsqrt).trans hprod
    let f := fun g n => ∫ X : G.Moduli g n (fun _ => 0),
      φ (sourceDenseSpectrumPointAg W hGraph R g n X) ∂wpProbability G g n
    refine (supercritical_genus_reindex f
      (∫ ξ : PointMeasure ℝ≥0, φ (id ξ) ∂(Q : Measure (PointMeasure ℝ≥0)))
      ?_ gs ns hgs hfast M hM hbound).congr' ?_
    · intro n hn M' hM' hbound'
      obtain ⟨⟨Q',hQ',hQ'law⟩,_⟩ := hIndexed n hn M' hM' hbound'
      have hEquality := poissonPointProcessLaw_unique quadraticLengthIntensity Q' Q hQ' hQ
      subst Q'
      exact hQ'law φ
    · filter_upwards [hgs.eventually_ge_atTop 1, hns.eventually_ge_atTop 2] with i hgi hni
      have heq : sourceDenseSpectrumPointAg W hGraph R (gs i) (ns i) =
          sourceScaledPoint SB (literalSequence W hGraph gs ns hs)
            (sequenceScaledCertificates W hGraph R gs ns hs) i := by
        funext X
        exact sourceDenseSpectrumPointAg_eq_source W hGraph R (gs i) (ns i) hgi hni X (hs i)
      dsimp only [f]
      rw [heq]
      rfl
  · intro t ht
    have h := supercritical_genus_reindex
      (fun g n => wpProbability G g n
        {X | t < supercriticalScale P g n * sourceActualGap W hGraph g n X})
      (ENNReal.ofReal (Real.exp (-t^2)))
      (fun n hn M' hM' hbound' => (hIndexed n hn M' hM' hbound').2 t ht)
      gs ns hgs hfast M hM hbound
    refine h.congr' (Eventually.of_forall (fun i => ?_))
    change wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) * sourceActualGap W hGraph (gs i) (ns i) X} =
      wpProbability G (gs i) (ns i)
        {X | t < supercriticalScale P (gs i) (ns i) *
          actualGapVariable (literalFamily W hGraph (gs i) (ns i) (hs i)) X}
    simp only [sourceActualGap, dite_eq_left (hs i)]

end WP.V5.Stage1.SupercriticalActualRates
