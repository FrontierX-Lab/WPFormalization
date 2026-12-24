import Papers.WP.Proof.Spectral.Supercritical.ActualRates.FullShortGeometry
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.CutGapSurvival
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningM1Gap

/-! The original same-source event in (17.5) follows from the proved
L.2 geometry with precisely the explicit finite-cut M.1 premise. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.EndpointCuts WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.PruningCapScoreComparison
open WP.Probability WP.V5.Stage1.ActualPointProcessMatching
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)

set_option maxHeartbeats 4000000 in
/-- The quantitative Neumann lower bound (17.5) on each piece of the
same original cut event. The paper's M.1 contract remains explicit. -/
theorem supercritical_cut_gap_event_of_finite_cut_m1
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    ∃ a C_M : ℝ, 0 < a ∧ 0 < C_M ∧ SupercriticalCutGapEvent A T AC Cuts W n a C_M := by
  obtain ⟨C_M, hC_M, hGeometry⟩ := original_supercritical_short_geometry_and_gaps
    A T AC Cuts W C MI RG hm1 M hM
  obtain ⟨a, ha, hGeometry⟩ := hGeometry C_M le_rfl
  let q g := primitivePlanarEffectiveScale g (n g)
  let R g := physicalP * (supercriticalCutoffs (q g) 0).2.2.2.1
  let δ g := (supercriticalCutoffs (q g) 0).1
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hP : 0 ≤ physicalP := by unfold physicalP; positivity
  have hR : ∀ᶠ g in atTop, 0 ≤ R g := (hQ.eventually_gt_atTop 0).mono
    (fun _ h => mul_nonneg hP (Real.rpow_nonneg h.le _))
  have hRδ : Tendsto (fun g => R g * δ g) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hQ).const_mul physicalP
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hQ.eventually_gt_atTop 0] with g hq
    change physicalP * (q g) ^ (-(1 / 20 : ℝ)) =
      (physicalP * (q g) ^ (1 / 20 : ℝ)) * (q g) ^ (-1 / 10 : ℝ)
    rw [mul_assoc, ← Real.rpow_add hq]
    congr 2
    norm_num
  obtain ⟨Bad, hBad, hProb, hGood⟩ := hGeometry n hn hDensity R hR hRδ
  refine ⟨a, C_M, ha, hC_M, Bad, hBad, hProb, ?_⟩
  filter_upwards [hGood, eventually_ge_atTop (1 : ℕ)] with g hG hg
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hFull, _, hRoot, _, hSide, _, _, _, _, hNative⟩ := hG X hX
  refine ⟨r, f, o, ho, root, side, ?_, ?_, ?_, hNative⟩
  · intro c
    rw [mem_pruningWaists]
    refine ⟨fun h => (hFull _).mp h.1, ?_⟩
    rintro ⟨j, rfl⟩
    exact ⟨(hFull _).mpr (mem_range_self _), _, (hSide j).2.2.2.1⟩
  · rw [← (Cuts.cut o X f ho).genus_eq, hRoot]
    omega
  · intro j
    exact ⟨(hSide j).1, (hSide j).2.1, (hSide j).2.2.2.1, (hSide j).2.2.2.2⟩

include Cuts in
/-- The original normalized spectral law (17.2) and the survival clause
of (17.3), both with the same explicit finite-cut M.1 dependency. -/
theorem source_supercritical_spectral_and_survival_of_finite_cut_m1
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (hm1 : SourceFiniteCutM1 A T AC)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) :
    (∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPointAg W hGraph R g (n g)) Q id) ∧
    ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun g => wpProbability G g (n g)
        {X | t < supercriticalScale P g (n g) * sourceActualGap W hGraph g (n g) X})
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2)))) := by
  obtain ⟨a, C_M, ha, hC_M, hSource⟩ :=
    supercritical_cut_gap_event_of_finite_cut_m1 A T AC Cuts W C MI RG hm1 n hn M hM hDensity
  refine ⟨source_supercritical_spectral_poisson_of_cut_gap_event A T AC Cuts W hGraph R
    C MI n hn M hM hDensity a C_M ha hC_M hSource, ?_⟩
  intro t ht
  exact source_supercritical_gap_survival_of_cut_gap_event A T AC Cuts W hGraph R
    C MI n hn M hM hDensity a C_M ha hC_M hSource t ht

end WP.V5.Stage1.SupercriticalActualRates
