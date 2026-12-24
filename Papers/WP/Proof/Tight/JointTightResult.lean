import Papers.WP.Proof.Tight.JointTightFinal
import Papers.WP.Proof.Tight.JointTightSurgeryClose
import Papers.WP.Proof.Local.TightReturnClose

/-! Five applications of integration and surgery to the joint WP measure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightResult
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.BasedCarrier
open TightWords TightGeometry WP.Tight WP.BoltzmannWp WP.Probability Filter
open scoped ENNReal NNReal _root_.Topology

open TightTopology TightBudget TightExtension TightSeparating TightConnected

theorem actual_uniform (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∫⁻ X, (actualTightSeparatingCount geodesics topology k
          (L / tightScale ((n : ℝ) / (g : ℝ))) X : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε :=
  TightFinal.actual_uniform k L hL

theorem source_scales (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ X, (actualTightSeparatingCount geodesics topology k
        (L / tightParameterScale (inverseY (connectedSaddle g n))) X : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        (actualTightSeparatingCount geodesics topology k
          (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X : ℝ≥0∞)
          ∂wpProbability jointGeometry g n) atTop (𝓝 0)) :=
  TightFinal.source_scales k L hL

theorem scaled_marked_bad_count_expectation_tendsto_zero
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (a B : ℝ) (hlo : 0 < a) (haB : a ≤ B) :
    Tendsto (fun j => ∫⁻ X, (scaledMarkedBadCount geodesics (gs j) r (ns j) a B X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability jointGeometry (gs j) (ns j)) atTop (𝓝 0) :=
  TightFinal.scaled_marked_bad_count_expectation_tendsto_zero
    (fun {g n} X => TightSurgeryClose.arc X (TightReturn.ready (g := g) (n := n) X))
    (fun {g n} X => TightSurgeryClose.self X (TightReturn.ready (g := g) (n := n) X))
    r gs ns hgs a B hlo haB

theorem tight_length_spectrum (n : ℕ → ℕ) :
    ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpProbability jointGeometry g (n g))
        (fun g => actualScaledTightPointMeasure geodesics g (n g)) QL (fun ξ => ξ) ∧
      ∀ B : ℝ, 0 ≤ B → Tendsto (fun g => wpProbability jointGeometry g (n g)
        {X | actualTightPrefixGood geodesics topology g (n g) B X}) atTop (𝓝 1) :=
  TightFinal.tight_length_spectrum
    (fun {g n} X => TightSurgeryClose.arc X (TightReturn.ready (g := g) (n := n) X))
    (fun {g n} X => TightSurgeryClose.self X (TightReturn.ready (g := g) (n := n) X)) n

theorem tight_boltzmann (μs : ℕ → ℝ) (hμs : ∀ g, μs g ∈ Ico (0 : ℝ) muCritical) :
    (∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpMixture jointGeometry g (parameter (μs g)))
        (fun g => physicalPointMeasure geodesics g (μs g) (hμs g)) QL (fun ξ => ξ)) ∧
    (∀ μ : ℝ, ∀ hμ : μ ∈ Ico (0 : ℝ) muCritical, Tendsto μs atTop (𝓝 μ) →
      letI := dilatedTightIntensity_locallyFinite (physicalScale μ) (physicalScale_pos μ hμ)
      ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLaw ℝ≥0 (dilatedTightIntensity (physicalScale μ)) QL ∧
        LawConverges (fun g => wpMixture jointGeometry g (parameter (μs g)))
          (fun g => actualLengthPointMeasure geodesics g 1 (by norm_num)) QL (fun ξ => ξ)) :=
  TightFinal.tight_boltzmann
    (fun {g n} X => TightSurgeryClose.arc X (TightReturn.ready (g := g) (n := n) X))
    (fun {g n} X => TightSurgeryClose.self X (TightReturn.ready (g := g) (n := n) X)) μs hμs

end WP.V5.GenuineChildCut.TightResult
end
