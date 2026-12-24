import Papers.WP.Proof.Spectral.Funnel.Energy.K20HarnackActual
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralMovingResidualRanks

/-! The positive initial ranks on the actual WP sample in Corollary 16.2
using the proved eigenfunction comparison on the universal cover. -/

noncomputable section
set_option autoImplicit false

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

/-- The first positive ranks are wholly residual through the given ordered energy. -/
theorem literal_moving_initial_ranks_are_residual_direct {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (Q : SpectralClassicalRegularity W (closed_source_graph_certificates W))
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (T : MulticurveTopology.{u, v, w, z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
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
          (∀ k ≤ j, ∃ ell, S.positiveEigenvalue X (k + 1) = some ell ∧ ell ≤ t.val) ∧
          sourceCuspWindow W hG g (n g) t.val X = 0 ∧
          ∀ e : ActualOperator.LowEnergy, 0 < e.val → e.val ≤ t.val →
            eigenspace (ActualOperator.laplacian (sourceLift W g (n g) hs X).group
              (hG g (n g) hs X)) e.val =
            Cusps.residualEigenspace ((literalCuspData W hG).atlas g (n g) hs X)
              (hG g (n g) hs X) e.val := by
  exact literal_moving_initial_ranks_are_residual A B W D Q S R b T AC Cuts RG MI
    positive_hyperbolic_eigenfunction_harnack n hc hp hRatio j

end WP.V5.Task2.CriticalMoving.Wrappers
