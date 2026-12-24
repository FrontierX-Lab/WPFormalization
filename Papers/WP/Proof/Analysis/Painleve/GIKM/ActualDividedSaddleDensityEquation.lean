import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleLowerTrace
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleAdditiveResidual
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourMatrixJumpReadout

/-! The true factored saddle jump satisfies its original nonlinear density equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory PainleveCauchyActual PainleveKapaevActual
open scoped NNReal

/-- Assemble the original phase-factored additive jump entrywise. -/
def actualDividedFiveComponentMatrixDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    KapaevFiveComponentMatrixDensity ρ := fun i j => actualDividedFiveComponentDensity h hx hZero i j

/-- On the original saddle the original additive density is the residual plus the lower
Cauchy trace times that residual, in the actual phase-factored space. -/
theorem actualDividedFiveComponent_saddle_densityEquation {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) {b : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound
      (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2)) i j) b)
    (i j : Fin 2) :
    let f := actualDividedFiveComponentMatrixDensity h hx hZero
    let u := kapaevFiveComponentMatrixBoundary h false f
    let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2))
    (f i j).1.2 = ((w + mulKapaevFiveComponentJump u w hw) i j).1.2 := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let f := actualDividedFiveComponentMatrixDensity h hx hZero
  let u := kapaevFiveComponentMatrixBoundary h false f
  let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x)
  let F : ContourMatrixDensity (volume : Measure ℝ) := fun i j => (f i j).1.2
  let U : ContourMatrixDensity (volume : Measure ℝ) := fun i j => (u i j).1.2
  let W : ContourMatrixDensity (volume : Measure ℝ) := fun i j => (w i j).1.2
  let p := kapaevSaddleHalfPhase a
  have hp : ∀ᵐ q ∂(volume : Measure ℝ), p q ≠ 0 := Filter.Eventually.of_forall fun _ => exp_ne_zero _
  have hF : ∀ᵐ q ∂(volume : Measure ℝ), ∀ k l,
      p q * F k l q = actualDividedSaddleAdditiveJump a x k l q := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
    filter_upwards [(memLp_actualDividedSaddleFactoredEntry h.positiveScale hx hZero k l).coeFn_toLp]
      with q hq
    change p q * ((memLp_actualDividedSaddleFactoredEntry h.positiveScale hx hZero k l).toLp _) q = _
    rw [hq]
    exact actualDividedSaddleFactoredEntry_restore a x k l q
  have hU : ∀ᵐ q ∂(volume : Measure ℝ),
      1 + Matrix.of (fun k l => U k l q) =
        actualDividedSaddleBranch a x (if q < 0 then -1 else 2) (saddleContour a q) := by
    have hU0 := ae_all_iff.mpr fun k => ae_all_iff.mpr fun l =>
      actualDividedFiveComponent_saddle_lowerTrace h hx hZero k l
    filter_upwards [hU0] with q hq
    ext k l
    exact hq k l
  have hW : ∀ᵐ q ∂(volume : Measure ℝ),
      p q • Matrix.of (fun k l => W k l q) =
        Matrix.of (fun k l => (kapaevFiveComponentPhysicalDensity h (w k l)).1.2 q) := by
    have hW0 := ae_all_iff.mpr fun k => ae_all_iff.mpr fun l =>
      kapaevMixedPhysicalDensity_saddle_ae h (w k l).1
    filter_upwards [hW0] with q hq
    ext k l
    change p q * (w k l).1.2 q = (kapaevMixedPhysicalDensity h (w k l).1).2 q
    rw [hq k l, mul_comm]
  have hJ : ∀ᵐ q ∂(volume : Measure ℝ), ∀ k l, p q * F k l q =
      ((1 + Matrix.of (fun r s => U r s q)) * (p q • Matrix.of (fun r s => W r s q))) k l := by
    filter_upwards [hF, hU, hW, actualDividedSaddleAdditiveJump_eq_branch_mul_residual h hx hZero]
      with q hf hu hw hq
    intro k l
    rw [hf k l, hu, hw]
    exact hq k l
  have hEq := contourMatrixDensity_eq_add_jump_of_phase F U W (fun k l => (hw k l).four.saddle) p hp hJ
  exact congrFun (congrFun hEq i) j

end WP.Analysis.PainleveKapaevSaddleActual
