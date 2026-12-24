import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleDensityEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedPositiveLowerTrace

/-! The finite positive component of the original nonlinear density equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory PainleveCauchyActual PainleveKapaevActual
open scoped NNReal

/-- The original finite positive density is its residual plus the actual lower trace times it. -/
theorem actualDividedFiveComponent_positive_densityEquation {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) {b : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound
      (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2)) i j) b)
    (i j : Fin 2) :
    let f := actualDividedFiveComponentMatrixDensity h hx hZero
    let u := kapaevFiveComponentMatrixBoundary h false f
    let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2))
    (f i j).2 = ((w + mulKapaevFiveComponentJump u w hw) i j).2 := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let f := actualDividedFiveComponentMatrixDensity h hx hZero
  let u := kapaevFiveComponentMatrixBoundary h false f
  let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x)
  let μ := kapaevPositiveAiryTailMeasure ρ
  let F : ContourMatrixDensity μ := fun i j => (f i j).2
  let U : ContourMatrixDensity μ := fun i j => (u i j).2
  let W : ContourMatrixDensity μ := fun i j => (w i j).2
  let p := kapaevPositiveAiryTailHalfPhase a ρ
  have hp : ∀ᵐ s ∂μ, p s ≠ 0 := Filter.Eventually.of_forall fun _ => exp_ne_zero _
  have hF : ∀ᵐ s ∂μ, ∀ k l, p s * F k l s =
      (actualDividedSaddleBranch a x (-1) (kapaevPositiveAiryTailPoint a ρ s) -
        actualDividedSaddleBranch a x 2 (kapaevPositiveAiryTailPoint a ρ s)) k l := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
    filter_upwards [(memLp_actualDividedPositiveFactoredEntry h hx k l).coeFn_toLp] with s hs
    change p s * ((memLp_actualDividedPositiveFactoredEntry h hx k l).toLp _) s = _
    rw [hs, actualDividedPositiveFactoredEntry_restore, Matrix.sub_apply]
  have hU : ∀ᵐ s ∂μ, 1 + Matrix.of (fun k l => U k l s) =
      actualDividedSaddleBranch a x 2 (kapaevPositiveAiryTailPoint a ρ s) := by
    have hU0 := ae_all_iff.mpr fun k => ae_all_iff.mpr fun l =>
      actualDividedFiveComponent_positive_lowerTrace h hx hZero k l
    filter_upwards [hU0] with s hs
    ext k l
    exact hs k l
  have hW : ∀ᵐ s ∂μ, p s • Matrix.of (fun k l => W k l s) =
      Matrix.of (fun k l => (kapaevFiveComponentPhysicalDensity h (w k l)).2 s) := by
    have hW0 := ae_all_iff.mpr fun k => ae_all_iff.mpr fun l =>
      kapaevPositiveTailPhysicalDensity_ae h (w k l).2
    filter_upwards [hW0] with s hs
    ext k l
    change p s * (w k l).2 s = kapaevPositiveTailPhysicalDensity h (w k l).2 s
    rw [hs k l, mul_comm]
  have hJ : ∀ᵐ s ∂μ, ∀ k l, p s * F k l s =
      ((1 + Matrix.of (fun i j => U i j s)) * (p s • Matrix.of (fun i j => W i j s))) k l := by
    filter_upwards [hF, hU, hW, actualDividedPositiveAdditive_eq_mul_residual h hx hZero]
      with s hf hu hw hs
    intro k l
    rw [hf k l, hu, hw, hs]
  have hEq := contourMatrixDensity_eq_add_jump_of_phase F U W (fun k l => (hw k l).positive) p hp hJ
  exact congrFun (congrFun hEq i) j

end WP.Analysis.PainleveKapaevSaddleActual
