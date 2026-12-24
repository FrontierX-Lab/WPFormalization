import Papers.WP.Proof.Spectral.FixedEnergy.RareGapProbability
import Papers.WP.Proof.Spectral.FixedEnergy.RareGapFixedTrial
import Papers.WP.Proof.Spectral.FixedEnergy.RarePantsMoments

/-! The original rare-gap reduction with the literal fixed-radius
geometric discard as its remaining source premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.NativeFullAssembly
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.SharpCountMatching
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Critical.DisjointPants
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory Filter Real WP.RandomGeometry
open scoped UpperHalfPlane _root_.Topology

/-- The same-source rare gap and one-mode law, conditional on finding a
measurable fixed-radius retained catalogue with negligible expected discard.
All Campbell and deterministic one-trial estimates are proved internally. -/
theorem wp_actual_rare_gap_of_fixed_radius_retained_catalogue
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4)
    (hRetained : ∀ u : ℝ, t < u → u < 1/4 → ∀ R₀ : ℝ, 0 < R₀ →
      ∃ C : ∀ g (X : G.Moduli g (n g) (fun _=>0)), Finset (H.Primitive g (n g) X),
        let C₀ g (X : G.Moduli g (n g) (fun _=>0)) :=
          (C g X).filter (fun γ => u ≤ 1/4-modelEnergy (H.length γ))
        (∀ᶠ g in atTop,
          Measurable (fun X => retainedPantsPhysicalCount H (C g X) u) ∧
          (∀ X, (∀ γ∈C₀ g X, ∃ U : Finset (Fin (n g)), H.planarSide γ = some U ∧ U.card=2) ∧
            (∀ γ∈C₀ g X, ∀ d∈C₀ g X, γ≠d → T.disjoint γ d)) ∧
          (∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _=>0)), ∀ γ∈C₀ g X,
            ∃ (o : T.Orbit g (n g) 1) (hγ : T.orbitMem o X (fun _ : Fin 1 => γ))
              (j : Fin (T.cut o).components), PantsLeafData (T.cut o) 0 j ∧
              let X₀ := A.ambient.model g (n g) X
              let h₀ := AC.complete_domain g (n g) X
              let l := sourceLift W g (n g) hs X
              let F₀ := cutClasses X₀.surface h₀ X₀.curves l (physicalCut A.ambient X (fun _ : Fin 1 => γ))
              ∀ z : ℍ, z ∈ cutOpen l.group F₀ →
                sourceImage X₀ h₀ l F₀ z = ((Cuts.cut o X (fun _ => γ) hγ).piece j).point ''
                  intrinsicInterior ((Cuts.cut o X (fun _ => γ) hγ).piece j).model →
                InjOn (ambientMap l.group F₀ z) (coreNeighborhood l.group F₀ z R₀))) ∧
        Tendsto (fun g => (∫ X : G.Moduli g (n g) (fun _=>0),
          ((pantsEnergyCount H X (1/4-u)-retainedPantsPhysicalCount H (C g X) u : ℕ):ℝ)
          ∂wpProbability G g (n g))/((n g:ℝ)^2/g)) atTop (𝓝 0)) :
    let μ g := wpProbability G g (n g)
    let Y g (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let N g := sourcePositiveCountNat W hG Q g (n g) (1/4-t) (sub_lt_self _ ht)
    let s g := (n g:ℝ)^2/g
    Tendsto (fun g => (∫ X,(N g X:ℝ) ∂μ g)/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X}/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X ∧ N g X=1}/(μ g).real {X | t ≤ Y g X}) atTop (𝓝 1) := by
  apply wp_actual_rare_gap_probability_and_single_mode W hG Q D S R F BG J PC b n hn hRare t ht htq
  intro u htu hu
  obtain ⟨R₀,hR₀,hTrial⟩ := wp_fixed_rare_gap_of_original_pants T AC Cuts D.slices A.bordered D.native
    FF hs03 hG Q n hn t u ht htu hu
  obtain ⟨C,hGeometry,hDiscard⟩ := hRetained u htu hu R₀ hR₀
  have hMeas := hGeometry.mono (fun _ h => h.1)
  have hCatalog := hGeometry.mono (fun _ h => h.2.1)
  obtain ⟨hI,hFirst,hPair⟩ := wp_retained_rare_pants_moments_of_expected_discard T MI FF n hn hRare
    u (ht.trans htu) hu C hMeas hCatalog hDiscard
  refine ⟨C,?_,hFirst,hPair⟩
  filter_upwards [hI,hTrial,hGeometry,eventually_ge_atTop (3:ℕ)] with g hI hTrial hGeometry hg
  refine ⟨hI.1,hI.2,?_⟩
  intro X hZ
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  change 0 < ((C g X).filter (fun γ => u ≤ 1/4-modelEnergy (H.length γ))).card at hZ
  obtain ⟨γ,hγ⟩ := Finset.card_pos.mp hZ
  obtain ⟨o,hO,j,hJ,hGood⟩ := hGeometry.2.2 hs X γ hγ
  exact hTrial hs X γ o hO j hJ (Finset.mem_filter.mp hγ).2 hGood

end WP.V5.Stage1.FixedEnergy
