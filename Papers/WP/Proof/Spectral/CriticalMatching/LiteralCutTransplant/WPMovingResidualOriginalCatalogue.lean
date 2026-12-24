import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingResidualCorollary
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCatalogueLimit
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueLowerTail
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingPhysicalModelPrefix

/-! The original Corollary 16.2 on the actual WP catalogue. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.RandomGeometry WP.Probability
open WP.V5.Spectral.HeckeScalarProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Stage1.CutNeighborhood
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.ActualCuspidalExclusion
open WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Critical.DisjointPants WP.V5.Stage1.EnergyIncrement
open WP.V5.Stage1.ActualPointProcessMatching
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

set_option maxHeartbeats 0 in
-- The proof transports the original residual and cuspidal laws through the matched catalogue.
/-- The original Corollary 16.2 with its longer cutoff radius and exact
original source residual and cuspidal observables. The original count
matching, uniform integrability and actual good catalogue are derived. -/
theorem wp_moving_residual_exhaustion_of_original_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u, v, w, uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hRatio : Tendsto (fun g => Real.log (1 / cuspScale g (n g)) /
      (cuspScale g (n g) * Real.log g)) atTop (𝓝 0)) :
    LawConverges (fun g=>wpProbability G g (n g))
      (fun g X=>(movingSourceResidualDeficitPoint hG Q g (n g) X,
        movingSourceCuspidalDeficitPoint hG Q g (n g) X))
          movingEdgePoissonLaw (fun ξ=>(ξ,emptyPointMeasure)) ∧
    (∀ a>0,
      Tendsto (fun g=>∫⁻ X,(movingSourceResidualDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a≤x.val} ∂wpProbability G g (n g)) atTop
        (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))) ∧
      Tendsto (fun g=>∫⁻ X,(movingSourceCuspidalDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a≤x.val} ∂wpProbability G g (n g)) atTop (𝓝 0)) ∧
    (∀ j : ℕ,Tendsto (fun g=>wpProbability G g (n g) {X | ¬∃ a>0,
      j ≤ movingSourcePrefixCount hG Q g (n g) a X ∧
      sourceCuspWindow W hG g (n g) (1/4-a*(cuspScale g (n g))^2) X=0}) atTop (𝓝 0)) ∧
    ∀ ε>0,Tendsto (fun g=>wpProbability G g (n g)
      {X | ε ≤ |(1/4 - movingSourceCuspidalGap hG Q g (n g) X) /
        (cuspScale g (n g))^2|}) atTop (𝓝 0) := by
  let c (g : ℕ) := cuspScale g (n g)
  have hRatioPos : ∀ᶠ g in atTop, 0 < Real.log (1 / c g) / (c g * Real.log g) := by
    filter_upwards [hp, hc.eventually_lt_const zero_lt_one, eventually_ge_atTop (2 : ℕ)]
      with g hg hSmall hg₂
    have hLog : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < g by omega))
    have hInv : 1 < 1 / c g := by
      apply (lt_div_iff₀ hg).mpr
      simpa using hSmall
    exact div_pos (Real.log_pos hInv) (mul_pos hg hLog)
  have hStrong : Tendsto (fun g => c g*Real.log g/Real.log (c g)⁻¹) atTop atTop := by
    have hSide : Tendsto (fun g => Real.log (1 / c g) / (c g * Real.log g))
        atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hRatio,hRatioPos⟩
    simpa only [Function.comp_def, inv_div, one_div] using tendsto_inv_nhdsGT_zero.comp hSide
  have hclog := moving_residual_regime_moving_growth c hc hp hStrong
  have hLog := (original_moving_log_waist_regime n hc hclog).2
  have hLaw := wp_moving_actual_vague_and_tail_means_of_original_catalogue A B W D T AC Cuts RG MI
    FF hs03 hG Q S R b FS BG J PC n hc hclog
  let radius (g : ℕ) := edgeResidualRadius g (c g) + 2
  have hR : ∀ᶠ g in atTop, 0 ≤ radius g := by
    apply Eventually.of_forall
    intro g
    unfold radius edgeResidualRadius WP.V5.Stage1.CriticalMovingNumerics.residualObservationRadius
    positivity
  have hRLog : Tendsto (fun g => radius g / Real.log (g : ℝ)) atTop (𝓝 0) := by
    have hInv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h := (edge_residual_radius_limits c hc hp hStrong).1.add (hInv.const_mul (2 : ℝ))
    simpa only [radius, div_eq_mul_inv, add_mul, Function.comp_apply, mul_zero, add_zero] using h
  refine wp_source_moving_residual_exhaustion_corollary_16_2 T AC Cuts MI D.slices A.bordered
    D.native FF hs03 hCY hG Q n hc hStrong ?_ ?_ ?_ hLaw.1 hLaw.2 ?_
  · intro a ha
    have hMatch := wp_moving_count_L1_of_original_catalogue B W D AC Cuts RG MI FF hs03 hG Q S R b
      FS BG J PC n hc hclog a ha
    have hN :=
      (actual_source_moving_count_mean G H A B W D hG Q S R b FS BG J PC n hc hp hLog a ha).1
    have hZ := moving_edge_full_model_count_eventually_integrable T MI n hc hp hLog a ha
    rw [← ENNReal.ofReal_zero]
    apply (ENNReal.tendsto_ofReal hMatch).congr'
    filter_upwards [hp,hN,hZ] with g hPos hN hZ
    let t : ℝ := 1/4-a*c g^2
    have ht : t < 1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hPos))
    have hNat (X : G.Moduli g (n g) (fun _ => 0)) :
        (movingSourcePrefixCount hG Q g (n g) a X : ℝ) =
          (sourcePositiveCount W hG Q g (n g) t X).toReal := by
      rw [movingSourcePrefixCount,dite_eq_left ht, ← ENNReal.toReal_natCast,
        sourcePositiveCountNat_cast]
    simp_rw [hNat]
    apply ofReal_integral_eq_lintegral_ofReal (hN.sub hZ).abs
    exact Eventually.of_forall fun _ => abs_nonneg _
  · intro a ha
    exact wp_moving_original_model_tail_of_good_discard AC Cuts W n MI hc hclog a ha
      (wp_moving_original_good_threshold_discard AC Cuts RG MI n W hc hclog a ha)
  · intro a ha η hη
    have hDiscard := wp_moving_original_good_threshold_discard_at_radius AC Cuts RG MI n W
      hc hclog radius hR hRLog a ha
    obtain ⟨E, hE, hGeometry⟩ := wp_moving_original_good_event_of_discard_at_radius AC Cuts W n
      radius hc hclog a η ha hη hR hDiscard
    refine ⟨E, hE, ?_⟩
    filter_upwards [hGeometry, eventually_ge_atTop (1 : ℕ)] with g hg hg₀
    dsimp only
    intro hs X hX
    obtain ⟨o, κ, hκ, leaf, hLeaf, hEnergy, hEmbed⟩ := hg hs X hX
    have hPlanar := moving_original_marked_pants_planar_sides X T hg₀ o κ hκ leaf hLeaf
    exact ⟨o, κ, hκ, leaf, hLeaf, fun i => ⟨hEnergy i, hPlanar i⟩, hEmbed⟩
  · intro j a ha
    exact wp_actual_moving_edge_lower_tail_probability hG Q n hp j a ha
      (wp_actual_moving_edge_joint_closed_tail_counts hG Q n hLaw 1 (fun _ => a) (fun _ => ha))

end WP.V5.Stage1.LiteralCutTransplant
