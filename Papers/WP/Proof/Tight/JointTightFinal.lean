import Papers.WP.Proof.Tight.JointTightAssignedAll
import Papers.WP.Proof.Tight.JointTightPointLaw
import Papers.WP.Proof.Tight.JointTightScales
import Papers.WP.Proof.Tight.JointTightNoTies
import Papers.WP.Proof.Tight.JointTightBudgetLaw

/-! Apply the joint WP integration and tie estimates to the tight length spectrum. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightFinal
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

local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.BasedCarrier
open TightWords TightGeometry WP.Tight WP.BoltzmannWp WP.Probability Filter
open scoped ENNReal NNReal _root_.Topology

open TightTopology TightBudget TightExtension TightSeparating TightConnected

local notation "MI₀" => TightAssignedAll.integration

theorem actual_uniform (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∫⁻ X, (actualTightSeparatingCount geodesics topology k
          (L / tightScale ((n : ℝ) / (g : ℝ))) X : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε :=
  TightScales.actual_uniform topology (MI₀) k L hL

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
  TightScales.source_scales topology (MI₀) k L hL

theorem no_ties (g n : ℕ) (hg : 2 ≤ g) :
    ∀ᵐ X ∂connectedCuspProbability jointGeometry g n, geodesics.NoSimpleLengthTies (X := X) := by
  unfold connectedCuspProbability
  exact Measure.ae_smul_measure (TightNoTies.no_ties_ae g n hg) _

variable (ha : ∀ {g n : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)),
    TightExtension.Arc X)
    (hn : ∀ {g n : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)),
    TightBudget.Self X)
include ha hn

theorem estimate : TightEventLaw.Estimate geodesics :=
  TightBudgetLaw.estimate (MI₀) no_ties ha hn

theorem scaled_marked_bad_count_expectation_tendsto_zero
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (a B : ℝ) (hlo : 0 < a) (haB : a ≤ B) :
    Tendsto (fun j => ∫⁻ X, (scaledMarkedBadCount geodesics (gs j) r (ns j) a B X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability jointGeometry (gs j) (ns j)) atTop (𝓝 0) :=
  estimate ha hn r gs ns hgs a B hlo haB

theorem tight_length_spectrum (n : ℕ → ℕ) :
    ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpProbability jointGeometry g (n g))
        (fun g => actualScaledTightPointMeasure geodesics g (n g)) QL (fun ξ => ξ) ∧
      ∀ B : ℝ, 0 ≤ B → Tendsto (fun g => wpProbability jointGeometry g (n g)
        {X | actualTightPrefixGood geodesics topology g (n g) B X}) atTop (𝓝 1) :=
  TightEventLaw.tight_length_spectrum geodesics topology (MI₀) (estimate ha hn)
    TightGeometry.borel n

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
  TightEventLaw.tight_boltzmann geodesics topology (MI₀) (estimate ha hn)
    TightGeometry.borel μs hμs

end WP.V5.GenuineChildCut.TightFinal
end
