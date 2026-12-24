import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalOrdered
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMomentOriginal

/-! The first original positive rank and the moments of the same WP gap. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory ProbabilityTheory WP.Probability
open WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.HeckeScalarProof
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.CriticalActualGap
open scoped ENNReal _root_.Topology

private theorem ordered_first_energy_eq_firstGap (ξ : PointMeasure ActualOperator.LowEnergy) :
    orderedCriticalEnergy ξ 0 = firstGap ξ := by
  have hOrder := orderedCriticalEnergy_mem_Icc ξ 0
  have hGap := firstGap_bounds ξ
  have hCut (t : ActualOperator.LowEnergy) :
      orderedCriticalEnergy ξ 0 ≤ t.val ↔ firstGap ξ ≤ t.val := by
    rw [orderedCriticalEnergy_le_iff,Nat.cast_zero,pos_iff_ne_zero]
    have h := WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void ξ t.val t.property.2
    change t.val < firstGap ξ ↔ ξ.toMeasure (Iic t) = 0 at h
    exact (not_congr h).symm.trans not_lt
  apply le_antisymm
  · by_contra! h
    let t : ActualOperator.LowEnergy := ⟨firstGap ξ,hGap.1,h.trans_le hOrder.2⟩
    exact h.not_ge ((hCut t).mpr le_rfl)
  · by_contra! h
    let t : ActualOperator.LowEnergy := ⟨orderedCriticalEnergy ξ 0,hOrder.1,h.trans_le hGap.2⟩
    exact h.not_ge ((hCut t).mp le_rfl)

/-- On the original physically cusped surface, the positive spectral gap
equals the first original positive rank, with the quarter convention when
there is no positive discrete energy below the essential spectrum. -/
theorem source_positive_cusp_gap_eq_original_first_energy {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG) (S : SpectralGeometry H)
    (R : HuangSpectralRealization G H A S) {g n : ℕ}
    (hs : WP.Stable g n) (hn : 0 < n) (X : G.Moduli g n (fun _ => 0)) :
    sourceActualGap W hG g n X = originalCriticalEnergy S X 0 := by
  rw [positive_cusp_source_gap_eq_firstGap hG Q g n hs hn X,← ordered_first_energy_eq_firstGap]
  exact source_orderedCriticalEnergy_eq_original A B W hG Q S R hs X 0

set_option maxHeartbeats 0 in
-- The moment limit identifies the literal first positive eigenvalue on the actual surface.
/-- Corollary 16.3's moment formulas on the first original positive
eigenvalue, the same repeated enumeration used by the moving rank law. -/
theorem literal_moving_first_energy_deficit_moments {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (Q : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    let E (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := 1/4-originalCriticalEnergy S X 0
    let M (g : ℕ) := ∫ X,E g X ∂wpProbability G g (n g)
    let c (g : ℕ) := cuspScale g (n g)
    let K₂ := edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^2)
    (∀ p : ℝ, 0<p → p<1 → Tendsto (fun g =>
      (∫ X,(E g X)^p ∂wpProbability G g (n g))/(c g)^(2*p)) atTop
        (𝓝 (edgeIntensityConstant^p*Real.Gamma (1-p)))) ∧
    (∃ E₀ : ℝ, 0<E₀ ∧ ∀ᶠ g : ℕ in atTop,
      |M g-(c g)^2/(4*Real.pi^2)*Real.log (1/c g)|≤E₀*(c g)^2) ∧
    (∀ p : ℝ, 1<p → Tendsto (fun g =>
      (∫ X,(E g X)^p ∂wpProbability G g (n g))/(c g)^2) atTop
      (𝓝 (edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^p)))) ∧
    (0<K₂ ∧ Tendsto (fun g => variance (E g) (wpProbability G g (n g))/(K₂*(c g)^2)) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0<ε → Tendsto (fun g =>
        (wpProbability G g (n g)).real {X | ε≤|E g X/M g|}) atTop (𝓝 0)) := by
  let hG := closed_source_graph_certificates W
  let E (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := 1/4-originalCriticalEnergy S X 0
  let D₀ (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := 1/4-sourceActualGap W hG g (n g) X
  have hEq : ∀ᶠ g in atTop, E g = D₀ g := by
    filter_upwards [(original_moving_log_waist_regime n hc hclog).1,eventually_ge_atTop (2:ℕ)]
      with g hPos hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hn : 0 < n g := by
      by_contra! hn
      have hz : n g = 0 := Nat.eq_zero_of_le_zero hn
      simp [cuspScale,hz] at hPos
    funext X
    exact congrArg (fun t : ℝ => 1/4-t)
      (source_positive_cusp_gap_eq_original_first_energy A B W hG Q S R hs hn X).symm
  have hs03 : WP.Stable 0 3 := by norm_num [WP.Stable]
  obtain ⟨hSmall,⟨K,hK,hMean⟩,hLarge,hVarPos,hVar,hRel⟩ :=
    wp_moving_gap_moments_16_8_10 A B W D T AC Cuts RG MI
      FunnelLongWaist.literalFunnelFamily hs03 hG Q S R b
      SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
      WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics n hc hclog
  refine ⟨?_,⟨K,hK,?_⟩,?_,hVarPos,?_,?_⟩
  · intro p hp hpp
    apply (hSmall p hp hpp).congr'
    filter_upwards [hEq] with g hg
    change (∫ X, (D₀ g X)^p ∂wpProbability G g (n g))/(cuspScale g (n g))^(2*p) =
      (∫ X, (E g X)^p ∂wpProbability G g (n g))/(cuspScale g (n g))^(2*p)
    rw [hg]
  · filter_upwards [hEq,hMean] with g hg hm
    change |(∫ X,E g X ∂wpProbability G g (n g)) -
      (cuspScale g (n g))^2/(4*Real.pi^2)*Real.log (1/cuspScale g (n g))| ≤ K*(cuspScale g (n g))^2
    rwa [hg]
  · intro p hp
    apply (hLarge p hp).congr'
    filter_upwards [hEq] with g hg
    change (∫ X, (D₀ g X)^p ∂wpProbability G g (n g))/(cuspScale g (n g))^2 =
      (∫ X, (E g X)^p ∂wpProbability G g (n g))/(cuspScale g (n g))^2
    rw [hg]
  · apply hVar.congr'
    filter_upwards [hEq] with g hg
    change variance (D₀ g) (wpProbability G g (n g)) /
      ((edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^2))*(cuspScale g (n g))^2) = _
    rw [← hg]
  · intro ε hε
    apply (hRel ε hε).congr'
    filter_upwards [hEq] with g hg
    change (wpProbability G g (n g)).real
      {X | ε≤|D₀ g X/(∫ Y, D₀ g Y ∂wpProbability G g (n g))|} =
      (wpProbability G g (n g)).real
      {X | ε≤|E g X/(∫ Y, E g Y ∂wpProbability G g (n g))|}
    rw [hg]

end WP.V5.Task2.CriticalMoving.Wrappers
