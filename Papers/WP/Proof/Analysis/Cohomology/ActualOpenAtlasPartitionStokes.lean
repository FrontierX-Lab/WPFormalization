import Papers.WP.Proof.Analysis.Cohomology.ActualFiniteQuotientPieceCancellation
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasStokesCutoff
import Papers.WP.Proof.Analysis.Cohomology.ActualRealExteriorCutoffPartition

/-! A partition on genuine quotient charts cancels the cutoff terms of
Stokes when its overlapping pieces have the same oriented lifted forms. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory
open scoped BigOperators Topology

namespace WP.Geometry.Cohomology.OpenAtlasIntegralCutoff

variable {ι A : Type} [Fintype ι] {n : ℕ}
  {C : OpenSmoothChartArrows ι A (RealChartPoint (n + 1))}

/-- Derivatives integrate to zero when the cutoffs come from one partition
and the two lifts of each overlap identify its weighted derivative form. -/
theorem topIntegral_differential_of_partition_lifts (P : OpenAtlasIntegralCutoff C)
    (G : ι → Type) (K : ι → ι → Type)
    [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    [∀ i j, Fintype (K i j)] [∀ i j, Nonempty (K i j)]
    (W : ι → ι → Set (RealChartPoint (n + 1))) (hW : ∀ i j, MeasurableSet (W i j))
    (L : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (C.chart i))
    (R : ∀ i j, FiniteQuotientOverlapLift (G j) (K i j) (W i j) (C.chart j))
    (ρ : ι → ι → RealChartPoint (n + 1) → ℝ)
    (hOne : ∀ i x, x ∈ C.chart i → ∑ j, ρ i j x = 1)
    (hDiff : ∀ i j x, x ∈ C.chart i → DifferentiableAt ℝ (ρ i j) x)
    (α : C.forms n) (θ : ι → ι → RealChartTopForm (n + 1)) :
    let cutoffTerm := fun i => realExteriorCutoffDerivative (P.weight i) (α.val i)
    let targetTerm := fun i j =>
      realChartWeight (P.weight j) (realExteriorCutoffDerivative (ρ j i) (α.val j))
    (∀ i j s x, x ∈ W i j →
      (realChartWeight (ρ i j) (cutoffTerm i) ((L i j).map s x)).compContinuousLinearMap
        ((L i j).differential s x) = θ i j x) →
    (∀ i j s x, x ∈ W i j →
      (targetTerm i j ((R i j).map s x)).compContinuousLinearMap
        ((R i j).differential s x) = θ i j x) →
    (∀ i j x, x ∈ C.chart i \ (⋃ s, (L i j).map s '' W i j) →
      realChartWeight (ρ i j) (cutoffTerm i) x (Pi.basisFun ℝ (Fin (n + 1))) = 0) →
    (∀ i j x, x ∈ C.chart j \ (⋃ s, (R i j).map s '' W i j) →
      targetTerm i j x (Pi.basisFun ℝ (Fin (n + 1))) = 0) →
    (∀ i j, Integrable (fun x =>
      realChartWeight (ρ i j) (cutoffTerm i) x (Pi.basisFun ℝ (Fin (n + 1))))) →
    (∀ i j, Integrable (fun x => targetTerm i j x (Pi.basisFun ℝ (Fin (n + 1))))) →
    P.topIntegral G (C.differential n α) = 0 := by
  intro cutoffTerm targetTerm hLeft hRight hLeftZero hRightZero hLeftInt hRightInt
  apply P.topIntegral_differential_of_cutoff_cancellation G α
  refine finiteQuotientTopIntegral_piece_cancellation G G K C.chart C.chart W
    (fun i => (C.chartOpen i).measurableSet) (fun j => (C.chartOpen j).measurableSet) hW
    L R cutoffTerm targetTerm ρ hOne θ hLeft hRight hLeftZero hRightZero hLeftInt hRightInt ?_
  intro j x hx
  have hGerm : (fun y => ∑ i, ρ j i y) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [(C.chartOpen j).mem_nhds hx] with y hy
    exact hOne j y hy
  have hSum := realExteriorCutoffDerivative_partition_sum (ρ j) (α.val j) x
    (fun i => hDiff j i x hx) hGerm
  change (∑ i, P.weight j x • realExteriorCutoffDerivative (ρ j i) (α.val j) x) = 0
  rw [← Finset.smul_sum, hSum, smul_zero]

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
