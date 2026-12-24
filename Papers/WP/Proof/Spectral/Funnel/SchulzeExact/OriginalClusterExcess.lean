import Papers.WP.Proof.Probability.PoissonProcessExistence
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalClusterPositive

/-! Window counts for the independent Poisson law decorated by the actual pants spectrum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.Probability WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.ActualOrientedPrimitive WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof

open WP.External.PantsCluster Filter

open WP.External ProbabilityTheory
open WP.Critical.PantsCluster (prefixCount prefixCount_poisson_moments)

def PhysicalExcess (c : ℝ) (Q : ProbabilityMeasure (PointMeasure ℝ≥0)) : Prop :=
  (∀ (L : ℝ≥0) (n : ℕ), MemLp (prefixCount L) n Q) ∧
  (∀ L : ℝ≥0, variance (prefixCount L) Q - (∫ ξ, prefixCount L ξ ∂Q) =
    ∫ s, windowMultiplicity L s * (windowMultiplicity L s - 1)
      ∂criticalPantsLengthIntensity c) ∧
  (∀ L : ℝ≥0, 2 * Real.arcosh 3 < L →
    (∫ ξ, prefixCount L ξ ∂Q) < variance (prefixCount L) Q) ∧
  ∀ (ρ : Measure ℝ≥0) [IsLocallyFiniteMeasure ρ], ¬ IsPoissonPointProcessLaw ℝ≥0 ρ Q

theorem original_cluster_overdispersion
    (c : ℝ) (hc : 0 < c) (QN QP : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hN : IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QN)
    (hP : IsPoissonPointProcessLaw ℝ≥0 (criticalPantsLengthIntensity c) QP) :
    PhysicalExcess c (clusterSuperpositionLaw QN QP) := by
  have he := clusterWindow_overdispersion _ _ QN QP hN hP
  have hpos (L : ℝ≥0) (hL : 2 * Real.arcosh 3 < L) :
      (∫ ξ, prefixCount L ξ ∂clusterSuperpositionLaw QN QP) <
        variance (prefixCount L) (clusterSuperpositionLaw QN QP) := by
    have hh := clusterWindow_excess_pos c hc L hL
    rw [← he L] at hh
    linarith
  refine ⟨clusterWindow_allMoments _ _ QN QP hN hP, he, hpos, ?_⟩
  intro ρ hρ hQ
  let L : ℝ≥0 := ⟨2 * Real.arcosh 3 + 1, by
    have := Real.arcosh_nonneg (x := 3) (by norm_num); linarith⟩
  have hL : 2 * Real.arcosh 3 < (L : ℝ) := by
    change 2 * Real.arcosh 3 < 2 * Real.arcosh 3 + 1
    linarith
  obtain ⟨_,hmean,hvar⟩ := prefixCount_poisson_moments ρ _ hQ L
  have hh := hpos L hL
  rw [hmean,hvar] at hh
  exact lt_irrefl _ hh

/-- The law uses the actual Poisson constructions. The sole parameter is c > 0. -/
theorem physical_cluster_nonpoisson (c : ℝ) (hc : 0 < c) :
    PhysicalExcess c (clusterSuperpositionLaw
      (poissonPointProcessLaw nonseparatingLengthIntensity)
      (poissonPointProcessLaw (criticalPantsLengthIntensity c))) :=
  original_cluster_overdispersion c hc _ _
    (poissonPointProcessLaw_isPoisson _) (poissonPointProcessLaw_isPoisson _)

end WP.V5.Spectral.SchulzeExact
