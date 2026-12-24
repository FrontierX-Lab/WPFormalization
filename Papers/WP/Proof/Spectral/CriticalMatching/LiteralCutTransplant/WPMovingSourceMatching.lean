import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountMatching
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingModelTails
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingCountMean

/-! The original moving count comparison (K.19), with the same-source
spectral mean and the two subsequent comparison conclusions proved internally. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open scoped UpperHalfPlane ENNReal _root_.Topology

/-- Exact same-source (K.19) given the original good-cut geometry of (K.11)
and the measurable retained catalogue and discard estimate of (K.12).
The fully positive spectral count mean (K.5), full model tails (K.12) and
lower-spectral probability (K.18) are all obtained on this source. -/
theorem wp_moving_count_L1_of_original_discard_and_good_event
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a : ℝ) (ha : 0 < a)
    (Gd : ∀ g, G.Moduli g (n g) (fun _ => 0) → ℕ) (hMeas : ∀ᶠ g in atTop, Measurable (Gd g))
    (hGood : ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      ∃ γ : Fin (Gd g X) → H.Primitive g (n g) X,
        Function.Injective γ ∧
        (∀ i, modelEnergy (H.length (γ i)) ≤ 1/4-a*(cuspScale g (n g))^2) ∧
        (∀ i, ∃ U : Finset (Fin (n g)), H.planarSide (γ i) = some U ∧ U.card = 2) ∧
        (∀ i j, i ≠ j → T.disjoint (γ i) (γ j)))
    (hDiscard : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        ((pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)-Gd g X:ℕ):ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0))
    (hGeometry : ∀ η > 0, ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)), X ∉ E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
          (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-(a+η)*c^2) ∧
          let B₀ := A.ambient.model g (n g) X
          let hc₀ := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A.ambient X κ)
          ∀ (z : Fin k → ℍ), (∀ i,z i ∈ cutOpen l.group F) →
          (∀ i, sourceImage B₀ hc₀ l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c))) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |(sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X).toReal-
        (pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2):ℝ)| ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hMean := (actual_source_moving_count_mean G H A B W D hG Q S R b FS BG J PC n hc hPos hLog a ha).2
  have hTails := wp_moving_model_tail_of_expected_discard T MI n hc hclog a ha Gd hMeas hGood hDiscard
  apply wp_moving_count_L1_of_moving_means_and_lower T MI hG Q n hc hclog a ha hTails _ hMean
  intro η hη
  exact wp_moving_count_probability_of_original_good_event T AC Cuts MI D.slices A.bordered D.native FF hs03
    hG Q n hc hclog a η ha hη (hGeometry η hη)

end WP.V5.Stage1.LiteralCutTransplant
