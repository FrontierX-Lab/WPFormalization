import Papers.WP.Proof.Spectral.WeilPetersson.LiteralMovingOrdered
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingResidualOriginalCatalogue
import Papers.WP.Proof.Spectral.CriticalMatching.UniformCuspidalExclusion.Source

/-! The initial residual spectrum in Corollary 16.2 on the original WP sample. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory WP.Probability WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.HeckeScalarProof
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Spectral.FunnelModes
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.CriticalSplit
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.UniformCuspidalExclusion
open WP.V5.Stage1.SharpCountMatching WP.V5.Stage1.LocalizedLowerCount
open scoped ENNReal _root_.Topology

private theorem source_cusp_prefix_zero_iff_lt_first {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    {A : AmbientRealization H} {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (t : ActualOperator.LowEnergy) :
    sourceCuspWindow W hG g n t.val X = 0 ↔
      t.val < orderedCriticalEnergy (actualCuspidalPoint W hG Q g n X) 0 := by
  have hPrefix := actualCuspidalPoint_prefix W hG Q g n t.val t.property.2 X
  rw [← PointMeasure.count_spec] at hPrefix
  change (actualCuspidalPoint W hG Q g n X).toMeasure (Iic t) = _ at hPrefix
  rw [← hPrefix, ← not_le, orderedCriticalEnergy_le_iff, Nat.cast_zero, not_lt]
  exact ⟨fun h => h.le,fun h => le_antisymm h bot_le⟩

set_option maxHeartbeats 0 in
-- The original ordered ranks are compared with the cuspidal window and residual masses.
/-- On a Borel event of WP probability tending to one, the first `j + 1`
original positive eigenvalues are below one quarter and every positive
eigenspace up to the last of these ranks is wholly residual. -/
theorem literal_moving_initial_ranks_are_residual {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (Q : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hCY : PositiveHyperbolicEigenfunctionHarnack)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hRatio : Tendsto (fun g => Real.log (1 / cuspScale g (n g)) /
      (cuspScale g (n g) * Real.log g)) atTop (𝓝 0)) (j : ℕ) :
    let hG := closed_source_graph_certificates W
    ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 1) ∧
      ∀ g X, X ∈ E g →
        ∃ (hs : WP.Stable g (n g)) (t : ActualOperator.LowEnergy),
          t.val = originalCriticalEnergy S X j ∧
          (∀ k ≤ j, ∃ ell, S.positiveEigenvalue X (k+1) = some ell ∧ ell ≤ t.val) ∧
          sourceCuspWindow W hG g (n g) t.val X = 0 ∧
          ∀ e : ActualOperator.LowEnergy, 0 < e.val → e.val ≤ t.val →
            eigenspace (ActualOperator.laplacian (sourceLift W g (n g) hs X).group
              (hG g (n g) hs X)) e.val =
            Cusps.residualEigenspace ((literalCuspData W hG).atlas g (n g) hs X)
              (hG g (n g) hs X) e.val := by
  classical
  let hG := closed_source_graph_certificates W
  let c (g : ℕ) := cuspScale g (n g)
  let μ (g : ℕ) := wpProbability G g (n g)
  let Y (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    orderedCriticalEnergy (sourceActualPoint W hG Q g (n g) X) j
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    orderedCriticalEnergy (actualCuspidalPoint W hG Q g (n g) X) 0
  let E (g : ℕ) := if WP.Stable g (n g) then {X | Y g X < Z g X} else ∅
  have hMeas (g : ℕ) : MeasurableSet (E g) := by
    unfold E
    split_ifs
    · exact measurableSet_lt
        ((continuous_orderedCriticalEnergy j).measurable.comp
          (sourceActualPoint_measurable W hG Q g (n g)))
        ((continuous_orderedCriticalEnergy 0).measurable.comp
          (actualCuspidalPoint_measurable W hG Q g (n g)))
    · exact MeasurableSet.empty
  have hZQuarter (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) : Z g X ≤ 1 / 4 :=
    (orderedCriticalEnergy_mem_Icc (actualCuspidalPoint W hG Q g (n g) X) 0).2
  have hStable : ∀ᶠ g in atTop, WP.Stable g (n g) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
    unfold WP.Stable
    omega
  have hs03 : WP.Stable 0 3 := by norm_num [WP.Stable]
  have hSource := wp_moving_residual_exhaustion_of_original_catalogue A B W D T AC Cuts RG MI
    FunnelLongWaist.literalFunnelFamily hs03 hCY hG Q S R b
    SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics n hc hp hRatio
  have hBad : Tendsto (fun g => μ g (E g)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hSource.2.2.1 (j+1)) (.of_forall fun _ => bot_le) ?_
    filter_upwards [hStable,hp] with g hs hg
    apply measure_mono
    intro X hX
    by_contra h
    change ¬¬ (∃ a > 0, j+1 ≤ movingSourcePrefixCount hG Q g (n g) a X ∧
        sourceCuspWindow W hG g (n g) (1/4-a*(c g)^2) X = 0) at h
    obtain ⟨a,ha,hCount,hCusp⟩ := not_not.mp h
    let t := 1/4-a*(c g)^2
    have ht : t < 1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hg))
    have hCount' : (j : ℝ≥0∞) < sourcePositiveCount W hG Q g (n g) t X := by
      rw [← sourcePositiveCountNat_cast W hG Q g (n g) t ht X, Nat.cast_lt]
      rw [movingSourcePrefixCount, dite_eq_left ht] at hCount
      exact Nat.lt_of_succ_le hCount
    have hDef := (source_moving_ordered_deficit_ge_iff hG Q g (n g) hs hg j X a ha).mpr hCount'
    rw [source_moving_ordered_deficit_eq_original A B W hG Q S R hs hg X j,
      le_div_iff₀ (sq_pos_of_pos hg)] at hDef
    have hBound : Y g X ≤ t := by
      change orderedCriticalEnergy (sourceActualPoint W hG Q g (n g) X) j ≤ t
      rw [source_orderedCriticalEnergy_eq_original A B W hG Q S R hs X j]
      dsimp only [t,c]
      linarith
    have hYNonneg : 0 ≤ Y g X :=
      (orderedCriticalEnergy_mem_Icc (sourceActualPoint W hG Q g (n g) X) j).1
    have hFirst := (source_cusp_prefix_zero_iff_lt_first W hG Q X
      ⟨t,hYNonneg.trans hBound,ht⟩).mp hCusp
    exact hX (by simpa only [E,ite_eq_left hs,mem_ofPred_eq] using hBound.trans_lt hFirst)
  refine ⟨E,hMeas,?_,?_⟩
  · have hGood := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (0:ℝ≥0∞)).comp hBad
    simp only [tsub_zero] at hGood
    apply hGood.congr'
    filter_upwards [hStable] with g hs
    let := wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
    change 1-μ g (E g)ᶜ = μ g (E g)
    rw [←measure_univ (μ := μ g),←measure_compl (hMeas g).compl (measure_ne_top _ _),compl_compl]
  · intro g X hX
    by_cases hs : WP.Stable g (n g)
    · simp only [E,ite_eq_left hs,mem_ofPred_eq] at hX
      have hEq : Y g X = originalCriticalEnergy S X j :=
        source_orderedCriticalEnergy_eq_original A B W hG Q S R hs X j
      have hYQuarter := hX.trans_le (hZQuarter g X)
      obtain ⟨ell,hj,hlt⟩ := (originalCriticalEnergy_present S X j).mp (hEq ▸ hYQuarter)
      have hY : Y g X = ell := by
        rw [hEq,originalCriticalEnergy,hj,Option.getD_some,min_eq_left hlt.le]
      let t : ActualOperator.LowEnergy := ⟨ell,(S.positive X _ ell hj).le,hlt⟩
      have hZero : sourceCuspWindow W hG g (n g) t.val X = 0 :=
        (source_cusp_prefix_zero_iff_lt_first W hG Q X t).mpr (show ell < Z g X from hY ▸ hX)
      refine ⟨hs,t,hY.symm.trans hEq,?_,hZero,
        source_cusp_window_zero_means_full_residual W hG Q hs X _ hZero⟩
      intro k hk
      obtain ⟨a,ha⟩ := S.initial_segment X (k+1) (j+1) ell (by omega) (by omega) hj
      exact ⟨a,ha,S.ordered X (k+1) (j+1) a ell (by omega) (by omega) ha hj⟩
    · simp [E,hs] at hX

end WP.V5.Task2.CriticalMoving.Wrappers
