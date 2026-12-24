import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingArrivalLaw
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCatalogueConsequences
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseOrderedLimit

/-! The joint ordered deficit convergence in Theorem 16.1. -/

noncomputable section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory ProbabilityTheory WP.Probability WP.RandomGeometry WP.External
open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Stage1.CoherentLift
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Spectral.HeckeScalarProof WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CutNeighborhood
open WP.V5.Stage1.ActualSpectralDeficit WP.V5.PreassignedCut
open scoped UpperHalfPlane ENNReal NNReal _root_.Topology

universe u v w uT

private theorem edgeConstant_pos : 0 < edgeIntensityConstant := by
  unfold edgeIntensityConstant
  positivity

/-- Read the original ranked moving deficit from the arrival time of the
same point measure. An absent rank has value zero. -/
def movingOrderedDeficit (ξ : PointMeasure EdgeDeficit) (k : ℕ) : ℝ :=
  edgeIntensityConstant / (orderedPoint (movingArrivalPoint ξ) k).toReal

set_option maxHeartbeats 7000000 in
-- The Poisson proof combines positivity and finiteness of the ordered arrivals.
theorem movingArrivalPoissonLaw_ae_orderedPoint_pos_finite :
    ∀ᵐ ξ ∂(movingArrivalPoissonLaw : Measure (PointMeasure ℝ≥0)),
      ∀ k, 0 < orderedPoint ξ k ∧ orderedPoint ξ k < ∞ := by
  have hFinite := poisson_ae_orderedPoint_finite_of_prefix_mass movingRateOneIntensity
    (by
      intro x hx
      refine ⟨Real.toNNReal x, ?_⟩
      rw [movingRateOneIntensity_prefix, ENNReal.coe_toReal, Real.coe_toNNReal x hx])
    movingArrivalPoissonLaw movingArrivalPoissonLaw_isPoisson
  have hZero : ∀ᵐ ξ ∂(movingArrivalPoissonLaw : Measure (PointMeasure ℝ≥0)),
      ξ.toMeasure {0} = 0 := by
    apply (lintegral_eq_zero_iff
      (pointMeasure_borel_eval_measurable (measurableSet_singleton (0:ℝ≥0)))).mp
    rw [poisson_pointMeasure_lintegral_eval ℝ≥0 movingRateOneIntensity movingArrivalPoissonLaw
      movingArrivalPoissonLaw_isPoisson _ (measurableSet_singleton (0:ℝ≥0))]
    exact measure_singleton _
  filter_upwards [hFinite, hZero] with ξ hF hz k
  refine ⟨lt_of_not_ge ?_, hF k⟩
  intro h
  have he : (nnrealPrefixWindow (0:ℝ≥0)).carrier = {0} := by ext x; simp [nnrealPrefixWindow]
  have hc := PointMeasure.count_spec ℝ≥0 ξ (nnrealPrefixWindow 0)
  rw [he, hz, eq_comm] at hc
  have hC : ξ.count ℝ≥0 (nnrealPrefixWindow 0) = 0 := by exact_mod_cast hc
  have hi := (orderedPoint_le_iff ξ k 0).mp (by simpa using h)
  omega

/-- The upper threshold readout of the ordered deficits retains exactly
the original multiplicity count, including a point on the threshold. -/
theorem movingOrderedDeficit_ge_iff (ξ : PointMeasure EdgeDeficit)
    (hf : ∀ a : ℝ, 0 < a → ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞)
    (k : ℕ) (a : ℝ) (ha : 0 < a) :
    a ≤ movingOrderedDeficit ξ k ↔
      (k : ℝ≥0∞) < ξ.toMeasure {x : EdgeDeficit | a ≤ x.val} := by
  let ζ := movingArrivalPoint ξ
  let r := orderedPoint ζ k
  let t : ℝ≥0 := ⟨edgeIntensityConstant / a, (div_pos edgeConstant_pos ha).le⟩
  have ht : 0 < t := div_pos edgeConstant_pos ha
  have hT := movingArrivalPoint_prefix ξ hf t
  rw [ite_eq_left ht,
    show edgeIntensityConstant / (t : ℝ) = a from div_div_cancel₀ edgeConstant_pos.ne'] at hT
  change ζ.toMeasure (nnrealPrefixWindow t).carrier = _ at hT
  have hZ := movingArrivalPoint_prefix ξ hf 0
  have hZ' : ζ.count ℝ≥0 (nnrealPrefixWindow 0) = 0 := by
    change ζ.toMeasure (nnrealPrefixWindow (0 : ℝ≥0)).carrier = _ at hZ
    rw [PointMeasure.count_spec, ite_eq_right (lt_irrefl (0:ℝ≥0))] at hZ
    exact_mod_cast hZ
  have hp : 0 < r := by
    have hR : ¬ r ≤ 0 := by
      intro h
      have hc := (orderedPoint_le_iff ζ k 0).mp (by simpa using h)
      omega
    exact lt_of_not_ge hR
  rw [← hT, PointMeasure.count_spec, Nat.cast_lt]
  rw [← orderedPoint_le_iff]
  change a ≤ edgeIntensityConstant / r.toReal ↔ r ≤ (t : ℝ≥0∞)
  by_cases hn : r = ∞
  · simp [hn, not_le_of_gt ha, ENNReal.coe_ne_top]
  · have hpos : 0 < r.toReal := ENNReal.toReal_pos hp.ne' hn
    rw [← ENNReal.toReal_le_toReal hn ENNReal.coe_ne_top, ENNReal.coe_toReal]
    change a ≤ edgeIntensityConstant / r.toReal ↔ r.toReal ≤ edgeIntensityConstant / a
    rw [le_div_iff₀ hpos, le_div_iff₀ ha, mul_comm a]

set_option maxHeartbeats 7000000 in
-- The pushforward argument elaborates the inverse transformation on ordered arrivals.
/-- The fixed descending deficit list converges jointly to the reciprocal
of the first rate-one arrival times with the original factor κ₀. -/
theorem moving_ordered_deficits_of_arrival_law {Ω : ℕ → Type*} [∀ g, MeasurableSpace (Ω g)]
    (μ : (g : ℕ) → Measure (Ω g)) (X : (g : ℕ) → Ω g → PointMeasure EdgeDeficit)
    (hP : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g)) (hX : ∀ g, Measurable (X g))
    (hLaw : LawConverges μ (fun g ω => movingArrivalPoint (X g ω)) movingArrivalPoissonLaw id)
    (r : ℕ) :
    LawConverges μ (fun g ω (i : Fin r) => movingOrderedDeficit (X g ω) i.val)
      movingArrivalPoissonLaw
        (fun ξ (i : Fin r) => edgeIntensityConstant / (orderedPoint ξ i.val).toReal) := by
  let Y (g : ℕ) (ω : Ω g) := orderedPoints r (movingArrivalPoint (X g ω))
  let φ (z : Fin r → ℝ≥0∞) (i : Fin r) := edgeIntensityConstant / (z i).toReal
  have hY : LawConverges μ Y movingArrivalPoissonLaw (orderedPoints r) :=
    lawConverges_continuous_map _ _ _ _ hLaw _ (continuous_orderedPoints r)
  have hφ : Measurable φ := Measurable.of_eval fun i => measurable_const.div
    (ENNReal.measurable_toReal.comp (measurable_pi_apply i))
  apply lawConverges_comp_of_eventually_ae_continuous μ Y
    movingArrivalPoissonLaw (orderedPoints r) φ hP
    (Eventually.of_forall fun g => ((continuous_orderedPoints r).measurable.comp
      (measurable_movingArrivalPoint.comp (hX g))).aemeasurable)
    (continuous_orderedPoints r).measurable.aemeasurable hφ ?_ hY
  filter_upwards [movingArrivalPoissonLaw_ae_orderedPoint_pos_finite] with ξ hξ
  apply continuousAt_pi.mpr
  intro i
  have hp := hξ i.val
  have hr : ContinuousAt (fun z : Fin r → ℝ≥0∞ => (z i).toReal) (orderedPoints r ξ) :=
    ContinuousAt.comp' (f := fun z : Fin r → ℝ≥0∞ => z i)
      (ENNReal.continuousAt_toReal hp.2.ne) (continuous_apply i).continuousAt
  exact continuousAt_const.div hr (ENNReal.toReal_pos hp.1.ne' hp.2.ne).ne'

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}

private theorem sourceDeficit_finiteTails
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) (hs : WP.Stable g n) (hc : 0 < cuspScale g n)
    (X : G.Moduli g n (fun _ => 0)) :
    ∀ a : ℝ, 0 < a →
      (movingSourceDeficitPoint hG Q g n X).toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞ := by
  intro a _
  rw [movingSourceDeficitPoint_upper_tail hG Q g n hs hc a X]
  exact (sourcePositiveCount_ne_top W hG Q g n _ X).lt_top

/-- On the original WP sample these are the literal positive discrete
eigenvalue ranks below one quarter, counted with multiplicity. -/
theorem source_moving_ordered_deficit_ge_iff
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) (hs : WP.Stable g n) (hc : 0 < cuspScale g n) (k : ℕ)
    (X : G.Moduli g n (fun _ => 0)) (a : ℝ) (ha : 0 < a) :
    a ≤ movingOrderedDeficit (movingSourceDeficitPoint hG Q g n X) k ↔
      (k : ℝ≥0∞) < sourcePositiveCount W hG Q g n (1/4-a*(cuspScale g n)^2) X := by
  rw [movingOrderedDeficit_ge_iff _ (sourceDeficit_finiteTails hG Q g n hs hc X) k a ha,
    movingSourceDeficitPoint_upper_tail hG Q g n hs hc a X]

set_option maxHeartbeats 7000000 in
-- The actual WP point measure and the limit are compared at the same ranks.
/-- The joint ordered-deficit conclusion of Theorem 16.1 on the original
WP source, with the marked physical catalogue and its loss proved. -/
theorem wp_moving_ordered_deficits_of_original_catalogue
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u, v, w, uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) (r : ℕ) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X (i : Fin r) => movingOrderedDeficit (movingSourceDeficitPoint hG Q g (n g) X) i.val)
      movingArrivalPoissonLaw
      (fun ξ (i : Fin r) => edgeIntensityConstant / (orderedPoint ξ i.val).toReal) := by
  have hS : ∀ᶠ g : ℕ in atTop, WP.Stable g (n g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    unfold WP.Stable
    omega
  have hP : ∀ᶠ g in atTop, IsProbabilityMeasure (wpProbability G g (n g)) :=
    hS.mono fun g hs => wpProbability_isProbabilityMeasure G g (n g) hs
      (Q.uniformRegularity.1 g (n g) hs)
  have hPos := (original_moving_log_waist_regime n hc hclog).1
  have hFinite : ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _ => 0)) (a : ℝ), 0 < a →
      (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a ≤ x.val} < ∞ := by
    filter_upwards [hS, hPos] with g hs hg
    exact sourceDeficit_finiteTails hG Q g (n g) hs hg
  have hLaw := wp_moving_actual_vague_and_tail_means_of_original_catalogue A B W D T AC Cuts RG MI
    FF hs03 hG Q S R b FS BG J PC n hc hclog
  have hMeas (g : ℕ) := movingSourceDeficitPoint_measurable hG Q g (n g)
  apply moving_ordered_deficits_of_arrival_law _ _ hP hMeas _ r
  exact moving_arrival_law_of_joint_tails _ _ hP hMeas hFinite
    (wp_actual_moving_edge_joint_closed_tail_counts hG Q n hLaw)

end WP.V5.Stage1.LiteralCutTransplant
