import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOrderedDeficits
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingLocalizedProbability

/-! Theorem 16.1 on the original normalized WP law and actual closed
Laplacian, including the joint ranks and simultaneous physical eigenmodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w t

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.HeckeScalarProof WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.LocalizedLowerCount
open scoped UpperHalfPlane ENNReal NNReal _root_.Topology

/-- The literal moving spectral edge of Theorem 16.1. The spectral law,
closed tails and means, actual gap defect, ordered deficits, and localized
real eigenfunctions all use the same normalized original WP source. -/
theorem wp_moving_spectral_edge_theorem16_1
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,t} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (hBump : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) :
    let μ (g : ℕ) := wpProbability G g (n g)
    let Ξ (g : ℕ) := movingSourceDeficitPoint hG Q g (n g)
    LawConverges μ Ξ movingEdgePoissonLaw id ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (Ξ g X).toMeasure {x : EdgeDeficit | a≤x.val} ∂μ g)
      atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a)))) ∧
    (∀ (d : ℕ) (a : Fin d → ℝ), (∀ i, 0 < a i) →
      LawConverges μ (fun g X i => (Ξ g X).toMeasure {x : EdgeDeficit | a i≤x.val}) movingEdgePoissonLaw
        (fun (ξ : PointMeasure EdgeDeficit) i => ξ.toMeasure {x : EdgeDeficit | a i≤x.val})) ∧
    LawConverges μ (fun g X => (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)
      (movingEdgeFrechetLaw : Measure ℝ) id ∧
    (∀ j : ℕ, Tendsto (fun g => (μ g).real {X | ¬MovingSimplePrefix j (Ξ g X)}) atTop (𝓝 0)) ∧
    (∀ j : ℕ, LawConverges μ
      (fun g X (i : Fin j) => movingOrderedDeficit (Ξ g X) i.val) movingArrivalPoissonLaw
      (fun ξ (i : Fin j) => edgeIntensityConstant / (orderedPoint ξ i.val).toReal)) ∧
    (∀ δ : ℝ, 0<δ → ∀ᶠ g in atTop, movingLocalizedAreaBound n g ≤ (g:ℝ)^δ) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (E g)) ∧ Tendsto (fun g => μ g (E g)) atTop (𝓝 1) ∧
        ∀ g X, X ∈ E g →
          OriginalMovingLocalizedPrefix (T:=T) (AC:=AC) hG g (n g) X j ε (movingLocalizedAreaBound n g) := by
  dsimp only
  have hLaw := wp_moving_actual_vague_and_tail_means_of_original_catalogue A B W D T AC Cuts RG MI FF
    hs03 hG Q S R hBump FS BG J PC n hc hclog
  obtain ⟨hJoint,hGap,hSimple⟩ := wp_moving_actual_closed_tails_frechet_and_simple_of_original_catalogue
    A B W D T AC Cuts RG MI FF hs03 hG Q S R hBump FS BG J PC n hc hclog
  have hOrdered := wp_moving_ordered_deficits_of_original_catalogue A B W D T AC Cuts RG MI FF
    hs03 hG Q S R hBump FS BG J PC n hc hclog
  have hLocalized := wp_moving_actual_localized_prefix_of_original_catalogue A B W D T AC Cuts RG MI FF
    hs03 hG Q S R hBump FS BG J PC n hc hclog
  exact ⟨hLaw.1,hLaw.2,hJoint,hGap,hSimple,hOrdered,(hLocalized 0 1 one_pos).1,
    fun j ε hε => wp_moving_actual_localized_prefix_measurable_event (AC:=AC) hG Q n j ε (hLocalized j ε hε).2⟩

end WP.V5.Stage1.LiteralCutTransplant
