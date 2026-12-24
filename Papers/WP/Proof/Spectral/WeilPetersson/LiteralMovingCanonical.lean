import Papers.WP.Proof.Spectral.WeilPetersson.LiteralMovingOrdered
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralMovingOrderedLocalization
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCatalogueConsequences
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump

/-! Theorem 16.1 on one original WP source and its actual moved spectrum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Task2.CriticalMoving.Wrappers

open Set Filter MeasureTheory WP.Probability WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral WP.V5.Spectral.CriticalCountProof
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Spectral.FullMultiplicity WP.V5.Spectral.HeckeScalarProof
open scoped ENNReal _root_.Topology

/-- The original moving edge theorem on the same repeated physical
spectrum, with the normalized smoothing function constructed in Mathlib. -/
theorem literal_moving_edge {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (Q : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    let hG := closed_source_graph_certificates W
    let c (g : ℕ) := cuspScale g (n g)
    let μ (g : ℕ) := wpProbability G g (n g)
    let Ξ (g : ℕ) := movingSourceDeficitPoint hG Q g (n g)
    (∀ᶠ g in atTop, ∃ hp : 0 < c g, ∀ X,
        (Ξ g X).toMeasure = Measure.sum (fun j : SubquarterIndex S X =>
          Measure.dirac (movingDeficitOfEnergy (c g) hp (indexEnergy S X j)))) ∧
    LawConverges μ Ξ movingEdgePoissonLaw id ∧
    (∀ a : ℝ, 0 < a → Tendsto
      (fun g => ∫⁻ X, (Ξ g X).toMeasure {x : EdgeDeficit | a ≤ x.val} ∂μ g)
      atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant / a)))) ∧
    (∀ (d : ℕ) (a : Fin d → ℝ), (∀ i, 0 < a i) →
      LawConverges μ (fun g X i => (Ξ g X).toMeasure {x : EdgeDeficit | a i ≤ x.val})
        movingEdgePoissonLaw
        (fun (ξ : PointMeasure EdgeDeficit) i => ξ.toMeasure {x : EdgeDeficit | a i ≤ x.val})) ∧
    (LawConverges μ (fun g X => (1/4 - sourceActualGap W hG g (n g) X) / (c g)^2)
        (movingEdgeFrechetLaw : Measure ℝ) id ∧
      ∀ x : ℝ, 0 < x →
        (movingEdgeFrechetLaw : Measure ℝ).real (Iic x) = Real.exp (-edgeIntensityConstant / x)) ∧
    (∀ r : ℕ, LawConverges μ
      (fun g X (i : Fin r) => (1/4 - originalCriticalEnergy S X i.val) / (c g)^2)
      movingArrivalPoissonLaw
      (fun ξ (i : Fin r) => edgeIntensityConstant / (orderedPoint ξ i.val).toReal)) ∧
    ∀ (j : ℕ) (ε : ℝ), 0 < ε →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ g in atTop, movingLocalizedAreaBound n g ≤ (g : ℝ)^δ) ∧
      ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
        (∀ g, MeasurableSet (E g)) ∧ Tendsto (fun g => μ g (E g)) atTop (𝓝 1) ∧
        ∀ g X, X ∈ E g → OriginalMovingOrderedLocalization (T := T) (AC := AC)
          hG S X j ε (movingLocalizedAreaBound n g) := by
  let hG := closed_source_graph_certificates W
  obtain ⟨hLaw, hMeans, hSum⟩ := literal_moving_deficit_poisson_and_tail_means A B W D
    Q S R normalizedHuangBump T AC Cuts RG MI n hc hclog
  have hPos := (original_moving_log_waist_regime n hc hclog).1
  have hTails := wp_actual_moving_edge_joint_closed_tail_counts hG Q n ⟨hLaw, hMeans⟩
  have hGap := actual_moving_frechet_of_vague_and_tail_means hG Q n hPos ⟨hLaw, hMeans⟩
  refine ⟨hSum, hLaw, hMeans, hTails, ⟨hGap, ?_⟩, ?_, ?_⟩
  · intro x hx
    exact (movingEdgeFrechetLaw_cdf x).trans (ite_eq_left hx)
  · exact literal_moving_ordered_eigenvalue_deficits A B W D Q S R normalizedHuangBump
      T AC Cuts RG MI n hc hclog
  · exact literal_moving_ordered_eigenfunction_localization A B W D Q S R normalizedHuangBump
      T AC Cuts RG MI n hc hclog

end WP.V5.Task2.CriticalMoving.Wrappers
