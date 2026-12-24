import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCatalogueConsequences
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFrechetSource
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingFractionalTail
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFrechetLaw
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingModelPoisson

/-! Diagram closure for the Fréchet spectral-edge law (16.5) on one
actual Weil–Petersson source, with the precise remaining geometry explicit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Real WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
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
open scoped UpperHalfPlane ENNReal _root_.Topology

private theorem original_fractional_moment_cutoff :
    IsMomentCutoff (fun t : ℝ => smoothTransition (2*t-1)) := by
  have hLin : ContDiff ℝ (⊤:ℕ∞) (fun t : ℝ => 2*t-1) := by fun_prop
  refine ⟨smoothTransition.contDiff.comp hLin,?_,?_,?_⟩
  · exact fun t => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  · intro t ht
    exact smoothTransition.zero_of_nonpos (by linarith : 2*t-1≤0)
  · intro t ht
    exact smoothTransition.one_of_one_le (by linarith : 1≤2*t-1)

/-- The original fractional moment limit (16.8), consuming the actual
same-source Fréchet law along with its original retained-geometry inputs. -/
theorem wp_moving_fractional_gap_moment_of_original_geometry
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
    (hRetained : ∀ (a : ℝ), 0 < a →
      ∃ Gd : ∀ g, G.Moduli g (n g) (fun _ => 0) → ℕ, (∀ᶠ g in atTop, Measurable (Gd g)) ∧
      (∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      ∃ γ : Fin (Gd g X) → H.Primitive g (n g) X,
        Function.Injective γ ∧
        (∀ i, modelEnergy (H.length (γ i)) ≤ 1/4-a*(cuspScale g (n g))^2) ∧
        (∀ i, ∃ U : Finset (Fin (n g)), H.planarSide (γ i) = some U ∧ U.card = 2) ∧
        (∀ i j, i ≠ j → T.disjoint (γ i) (γ j))) ∧
      ∀ r : ℕ, 0 < r → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        let s := edgeWaistCutoff a (cuspScale g (n g))
        ((windowCount T X s (fun _ : Fin r => Icc 0 s)-(Gd g X).descFactorial r : ℕ):ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0))
    (hGeometry : ∀ (a : ℝ), 0 < a → ∀ η > 0, ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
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
          Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c))) (p : ℝ) (hp : 0<p) (hp₁ : p<1) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _=>0),
      ((1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)^p
        ∂wpProbability G g (n g)) atTop (𝓝 (edgeIntensityConstant^p*Real.Gamma (1-p))) := by
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  exact actual_source_fractional_gap_moment_of_frechet_law G H A B W D hG Q S R b FS BG J PC
    n hc hPos hLog _ original_fractional_moment_cutoff p hp hp₁
    (wp_moving_actual_gap_frechet_of_original_geometry A B W D T AC Cuts MI FF hs03 hG Q S R b
      FS BG J PC n hc hclog hRetained hGeometry)

/-- The original fractional gap moments consume the actual moving-edge
law on the same WP spectrum. The marked catalogue loss used to obtain
that Fréchet law is supplied by the original rooted geometry. -/
theorem wp_moving_fractional_gap_moment_of_original_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (p : ℝ) (hp : 0<p) (hp₁ : p<1) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _=>0),
      ((1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)^p
        ∂wpProbability G g (n g)) atTop (𝓝 (edgeIntensityConstant^p*Real.Gamma (1-p))) := by
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hFrechet := (wp_moving_actual_closed_tails_frechet_and_simple_of_original_catalogue
    A B W D T AC Cuts RG MI FF hs03 hG Q S R b FS BG J PC n hc hclog).2.1
  exact actual_source_fractional_gap_moment_of_frechet_law G H A B W D hG Q S R b FS BG J PC
    n hc hPos hLog _ original_fractional_moment_cutoff p hp hp₁ hFrechet

end WP.V5.Stage1.LiteralCutTransplant
