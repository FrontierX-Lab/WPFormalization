import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalOrdered
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOrderedDeficits

/-! The original moving deficits read the physical repeated eigenvalues. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory WP.Probability WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral WP.V5.Spectral.CriticalCountProof
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Spectral.HeckeScalarProof
open WP.V5.Spectral.FullMultiplicity WP.V5.AmbientSpectral
open scoped ENNReal _root_.Topology

/-- Equality of the whole moved measure with the sum indexed by the
original repeated positive subquarter eigenvalues. -/
theorem source_moving_deficit_measure_eq_original_sum {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG) (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) {g n : ℕ}
    (hs : WP.Stable g n) (hc : 0 < cuspScale g n)
    (X : G.Moduli g n (fun _ => 0)) :
    (movingSourceDeficitPoint hG Q g n X).toMeasure =
      Measure.sum (fun j : SubquarterIndex S X =>
        Measure.dirac (movingDeficitOfEnergy (cuspScale g n) hc (indexEnergy S X j))) := by
  have hm : Measurable (movingDeficitOfEnergy (cuspScale g n) hc) := by
    apply Continuous.measurable
    apply Continuous.subtype_mk
    exact (continuous_const.sub continuous_subtype_val).div_const _
  rw [movingSourceDeficitPoint,dite_eq_left hc,Function.comp_apply,
    sourceActualPoint_of_stable W hG Q g n hs X]
  change (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hG g n hs X)).map
    (movingDeficitOfEnergy (cuspScale g n) hc) = _
  rw [WP.V5.AmbientMultiplicity.actual_lowEnergyMeasure_eq_source S A.ambient
    (AmbientSpectralRealization.ofLegacy R) B W hG g n hs X,sourceEnergyMeasure,
    Measure.map_sum hm.aemeasurable]
  exact congrArg Measure.sum (funext fun _ => Measure.map_dirac' hm _)

/-- The same true repeated eigenvalue sum supports the moving edge Poisson
law and the means of all its closed upper tails. -/
theorem literal_moving_deficit_poisson_and_tail_means {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (Q : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) :
    let μ (g : ℕ) := wpProbability G g (n g)
    let Ξ (g : ℕ) := movingSourceDeficitPoint (closed_source_graph_certificates W) Q g (n g)
    LawConverges μ Ξ movingEdgePoissonLaw id ∧
    (∀ a : ℝ, 0 < a → Tendsto
      (fun g => ∫⁻ X, (Ξ g X).toMeasure {x : EdgeDeficit | a ≤ x.val} ∂μ g)
      atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a)))) ∧
    ∀ᶠ g in atTop, ∃ hp : 0 < cuspScale g (n g), ∀ X,
      (Ξ g X).toMeasure = Measure.sum (fun j : SubquarterIndex S X =>
        Measure.dirac (movingDeficitOfEnergy (cuspScale g (n g)) hp (indexEnergy S X j))) := by
  let hG := closed_source_graph_certificates W
  have hs03 : WP.Stable 0 3 := by norm_num [WP.Stable]
  have h := wp_moving_actual_vague_and_tail_means_of_original_catalogue A B W D T AC Cuts RG MI
    FunnelLongWaist.literalFunnelFamily hs03 hG Q S R b
    SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics n hc hclog
  refine ⟨h.1,h.2,?_⟩
  filter_upwards [(original_moving_log_waist_regime n hc hclog).1,eventually_ge_atTop (2:ℕ)]
    with g hp hg
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  exact ⟨hp,source_moving_deficit_measure_eq_original_sum A B W hG Q S R hs hp⟩

/-- The deficit read from the moved point measure is exactly the normalized
deficit of the same original repeated eigenvalue. An absent rank has
zero deficit through the original quarter convention. -/
theorem source_moving_ordered_deficit_eq_original {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG) (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) {g n : ℕ}
    (hs : WP.Stable g n) (hc : 0 < cuspScale g n)
    (X : G.Moduli g n (fun _ => 0)) (j : ℕ) :
    movingOrderedDeficit (movingSourceDeficitPoint hG Q g n X) j =
      (1/4-originalCriticalEnergy S X j)/(cuspScale g n)^2 := by
  let ξ := sourceActualPoint W hG Q g n X
  let f := movingOrderedDeficit (movingSourceDeficitPoint hG Q g n X) j
  let e := originalCriticalEnergy S X j
  let c := cuspScale g n
  let d := (1/4-e)/c^2
  have hE₀ : 0 ≤ e := by
    unfold e originalCriticalEnergy
    apply le_min _ (by norm_num)
    cases h : S.positiveEigenvalue X (j+1) with
    | none => norm_num
    | some ell => exact (S.positive X _ ell h).le
  have hE₁ : e ≤ 1/4 := min_le_right _ _
  have hD : 0 ≤ d := div_nonneg (sub_nonneg.mpr hE₁) (sq_nonneg c)
  have hF : 0 ≤ f := by
    unfold f movingOrderedDeficit edgeIntensityConstant
    positivity
  have hRank : orderedCriticalEnergy ξ j = e :=
    source_orderedCriticalEnergy_eq_original A B W hG Q S R hs X j
  have hCuts (a : ℝ) (ha : 0 < a) : a ≤ f ↔ a ≤ d := by
    have hc₂ := sq_pos_of_pos hc
    let t := 1/4-a*c^2
    have hT : t < 1/4 := sub_lt_self _ (mul_pos ha hc₂)
    change a ≤ f ↔ a ≤ (1/4-e)/c^2
    rw [le_div_iff₀ hc₂]
    have hRearrange : a*c^2 ≤ 1/4-e ↔ e ≤ t := by
      dsimp only [t]
      constructor <;> intro h <;> linarith
    rw [hRearrange]
    change a ≤ movingOrderedDeficit (movingSourceDeficitPoint hG Q g n X) j ↔ e ≤ t
    rw [source_moving_ordered_deficit_ge_iff hG Q g n hs hc j X a ha]
    by_cases ht : 0 ≤ t
    · let u : ActualOperator.LowEnergy := ⟨t,ht,hT⟩
      have hCount : sourcePositiveCount W hG Q g n t X = ξ.toMeasure (Iic u) := by
        rw [sourcePositiveCount_of_stable W hG Q g n hs]
        dsimp only [ξ]
        rw [sourceActualPoint_of_stable W hG Q g n hs]
        rfl
      change (j:ℝ≥0∞) < sourcePositiveCount W hG Q g n t X ↔ e ≤ t
      rw [hCount,←orderedCriticalEnergy_le_iff,hRank]
    · have hEmpty : {x : ActualOperator.LowEnergy | x.val ≤ t} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => ht (x.property.1.trans hx)
      change (j:ℝ≥0∞) < sourcePositiveCount W hG Q g n t X ↔ e ≤ t
      rw [sourcePositiveCount_of_stable W hG Q g n hs,hEmpty,measure_empty]
      exact ⟨fun h => (not_lt_of_ge bot_le h).elim,fun h => (ht (hE₀.trans h)).elim⟩
  change f = d
  apply le_antisymm
  · by_contra! h
    exact h.not_ge ((hCuts f (hD.trans_lt h)).mp le_rfl)
  · by_contra! h
    exact h.not_ge ((hCuts d (hF.trans_lt h)).mpr le_rfl)

/-- The joint limit in Theorem 16.1 for the normalized deficits of the
original repeated eigenvalue list on the same WP surface. -/
theorem literal_moving_ordered_eigenvalue_deficits {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (Q : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) (r : ℕ) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X (i : Fin r) => (1/4-originalCriticalEnergy S X i.val)/(cuspScale g (n g))^2)
      movingArrivalPoissonLaw
      (fun ξ (i : Fin r) => edgeIntensityConstant/(orderedPoint ξ i.val).toReal) := by
  let hG := closed_source_graph_certificates W
  have hs03 : WP.Stable 0 3 := by norm_num [WP.Stable]
  have h := wp_moving_ordered_deficits_of_original_catalogue A B W D T AC Cuts RG MI
    FunnelLongWaist.literalFunnelFamily hs03 hG Q S R b
    SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics n hc hclog r
  intro f
  apply (h f).congr'
  filter_upwards [(original_moving_log_waist_regime n hc hclog).1,eventually_ge_atTop (2:ℕ)]
    with g hg hg₂
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  apply integral_congr_ae
  exact Eventually.of_forall fun X => congrArg f (funext fun i =>
    source_moving_ordered_deficit_eq_original A B W hG Q S R hs hg X i.val)

end WP.V5.Task2.CriticalMoving.Wrappers
