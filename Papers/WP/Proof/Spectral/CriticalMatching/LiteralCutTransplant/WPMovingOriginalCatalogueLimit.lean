import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueSource
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalMixedDiscard
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFrechetSource
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMixedModel
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingTailRetention
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingBinFirstDiscard

/-! The original moving spectral process through its actual good-pants
catalogue and the normalized WP discard estimate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Spectral.HeckeScalarProof
open scoped UpperHalfPlane ENNReal NNReal _root_.Topology

/-- The original §16.1 vague law and upper-tail means use the actual
catalogue and its cut estimates, with both original geometric retention
premises constructed on the same WP family. -/
theorem wp_moving_actual_vague_and_tail_means_of_original_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id ∧
    ∀ a : ℝ, 0 < a → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
      (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
      ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))) := by
  apply wp_moving_actual_vague_and_tail_means_of_original_geometry A B W D T AC Cuts MI FF hs03
    hG Q S R b FS BG J PC n hc hclog
  · intro a ha η hη
    exact wp_moving_original_good_event_of_discard AC Cuts W n hc hclog a η ha hη
      (wp_moving_original_good_threshold_discard AC Cuts RG MI n W hc hclog a ha)
  · intro d a₀ ha₀ a b hMin hab hWindows
    have hDis : Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hi hj
      let y : EdgeDeficit := ⟨x,(ha₀.trans_le (hMin i)).trans_le hi.1⟩
      exact Set.disjoint_left.mp (hWindows hij)
        (show y ∈ (movingDeficitWindow (a i) (b i) (ha₀.trans_le (hMin i))).carrier from hi)
        (show y ∈ (movingDeficitWindow (a j) (b j) (ha₀.trans_le (hMin j))).carrier from hj)
    let l := fun g hs X => sourceLift W g (n g) hs X
    obtain ⟨hMeas,hGood⟩ := originalMovingGoodCounts_certified_bins AC Cuts n l a₀ a b B hc
      (original_moving_log_waist_regime n hc hclog).1 ha₀ hMin hab hDis
    exact ⟨originalMovingGoodCounts AC Cuts n l a₀ a b,hMeas,hGood,
      wp_moving_original_good_mixed_discard AC Cuts RG MI n l hc hclog a₀ a b ha₀ hMin hab hDis⟩

/-- The (K.19) L¹ comparison for the actual model and original WP
spectral counts follows from the same physical closed-tail discard. -/
theorem wp_moving_count_L1_of_original_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {T : MulticurveTopology.{u,v,w,uT} G H}
    {A : HuangCarrierGeometry G H} (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |(sourcePositiveCount W hG Q g (n g) (1/4 - a*(cuspScale g (n g))^2) X).toReal -
        (pantsEnergyCount H X (1/4 - a*(cuspScale g (n g))^2) : ℝ)| ∂wpProbability G g (n g)) atTop (𝓝 0) :=
  wp_moving_count_L1_of_original_good_discard B W D AC Cuts MI FF hs03 hG Q S R b FS BG J PC
    n hc hclog a ha (wp_moving_original_good_threshold_discard AC Cuts RG MI n W hc hclog a ha)

end WP.V5.Stage1.LiteralCutTransplant
