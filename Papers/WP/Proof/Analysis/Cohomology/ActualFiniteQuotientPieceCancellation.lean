import Papers.WP.Proof.Analysis.Cohomology.ActualFiniteQuotientPartitionExchange

/-! Finite sums of chart top forms can be cancelled after transporting their
local pieces to a second quotient cover through actual overlap lifts. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory Set
open scoped BigOperators

namespace WP.Geometry.Cohomology

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

/-- Cut each form by the second partition and transfer each piece through the
shared local cover. It suffices that the transported forms sum pointwise to
zero in each chart of the second cover. -/
theorem finiteQuotientTopIntegral_piece_cancellation
    (G : I → Type) (H : J → Type) (K : I → J → Type)
    [∀ i, Fintype (G i)] [∀ j, Fintype (H j)] [∀ i j, Fintype (K i j)]
    [∀ i, Nonempty (G i)] [∀ j, Nonempty (H j)] [∀ i j, Nonempty (K i j)]
    (U : I → Set (RealChartPoint d)) (V : J → Set (RealChartPoint d))
    (W : I → J → Set (RealChartPoint d))
    (hU : ∀ i, MeasurableSet (U i)) (hV : ∀ j, MeasurableSet (V j))
    (hW : ∀ i j, MeasurableSet (W i j))
    (leftLift : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (U i))
    (rightLift : ∀ i j, FiniteQuotientOverlapLift (H j) (K i j) (W i j) (V j))
    (α : I → RealChartTopForm d) (β : I → J → RealChartTopForm d)
    (cut : I → J → RealChartPoint d → ℝ)
    (hOne : ∀ i x, x ∈ U i → ∑ j, cut i j x = 1)
    (θ : I → J → RealChartTopForm d)
    (hLeftPull : ∀ i j p x, x ∈ W i j →
      (realChartWeight (cut i j) (α i) ((leftLift i j).map p x)).compContinuousLinearMap
        ((leftLift i j).differential p x) = θ i j x)
    (hRightPull : ∀ i j p x, x ∈ W i j →
      (β i j ((rightLift i j).map p x)).compContinuousLinearMap
        ((rightLift i j).differential p x) = θ i j x)
    (hLeftZero : ∀ i j x, x ∈ U i \ (⋃ p, (leftLift i j).map p '' W i j) →
      realChartWeight (cut i j) (α i) x (Pi.basisFun ℝ (Fin d)) = 0)
    (hRightZero : ∀ i j x, x ∈ V j \ (⋃ p, (rightLift i j).map p '' W i j) →
      β i j x (Pi.basisFun ℝ (Fin d)) = 0)
    (hLeftInt : ∀ i j, Integrable
      (fun x => realChartWeight (cut i j) (α i) x (Pi.basisFun ℝ (Fin d))))
    (hRightInt : ∀ i j, Integrable (fun x => β i j x (Pi.basisFun ℝ (Fin d))))
    (hSum : ∀ j x, x ∈ V j → ∑ i, β i j x = 0) :
    ∑ i, finiteQuotientTopIntegral (G i) (U i) (α i) = 0 := by
  have hPair (i : I) (j : J) :
      finiteQuotientTopIntegral (G i) (U i) (realChartWeight (cut i j) (α i)) =
        finiteQuotientTopIntegral (H j) (V j) (β i j) := by
    exact (finiteQuotientTopIntegral_eq_on_overlapLift (hU i) (hW i j) (leftLift i j) _ (θ i j)
      (hLeftPull i j) (hLeftZero i j) (hLeftInt i j)).trans
      (finiteQuotientTopIntegral_eq_on_overlapLift (hV j) (hW i j) (rightLift i j) _ (θ i j)
        (hRightPull i j) (hRightZero i j) (hRightInt i j)).symm
  calc
    _ = ∑ i, ∑ j, finiteQuotientTopIntegral (G i) (U i) (realChartWeight (cut i j) (α i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact finiteQuotientTopIntegral_partition (U i) (hU i) _ (cut i)
        (hOne i) (fun j => (hLeftInt i j).integrableOn)
    _ = ∑ j, ∑ i, finiteQuotientTopIntegral (H j) (V j) (β i j) := by
      simp_rw [hPair]
      exact Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp only [finiteQuotientTopIntegral, realChartTopIntegral, ← Finset.mul_sum]
      rw [← integral_finsetSum Finset.univ (fun i _ => (hRightInt i j).integrableOn)]
      have hZero : (fun x => ∑ i, β i j x (Pi.basisFun ℝ (Fin d))) =ᵐ[volume.restrict (V j)] 0 := by
        filter_upwards [ae_restrict_mem (hV j)] with x hx
        let ev := ContinuousAlternatingMap.apply ℝ (RealChartPoint d) ℝ (Pi.basisFun ℝ (Fin d))
        change ∑ i, ev (β i j x) = 0
        rw [← map_sum, hSum j x hx, _root_.map_zero]
      rw [integral_congr_ae hZero]
      simp

end WP.Geometry.Cohomology
