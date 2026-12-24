import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleDensityEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorLowerTrace

/-! The original two exterior components of the nonlinear density equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory Set PainleveCauchyActual PainleveKapaevActual
open scoped NNReal

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
private abbrev exteriorPart {ρ : ℝ} (upper : Bool) (f : KapaevFiveComponentDensity ρ) : CauchyHalfRayL2 :=
  if upper then f.1.1.2.1 else f.1.1.2.2

/-- On either original exterior ray, the factored additive jump satisfies the bounded jump equation. -/
theorem actualDividedFiveComponent_exterior_densityEquation {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) {b : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound
      (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2)) i j) b)
    (upper : Bool) (i j : Fin 2) :
    let f := actualDividedFiveComponentMatrixDensity h hx hZero
    let u := kapaevFiveComponentMatrixBoundary h false f
    let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2))
    exteriorPart upper (f i j) = exteriorPart upper ((w + mulKapaevFiveComponentJump u w hw) i j) := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let f := actualDividedFiveComponentMatrixDensity h hx hZero
  let u := kapaevFiveComponentMatrixBoundary h false f
  let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x)
  let F : ContourMatrixDensity rayMeasure := fun i j => exteriorPart upper (f i j)
  let U : ContourMatrixDensity rayMeasure := fun i j => exteriorPart upper (u i j)
  let W : ContourMatrixDensity rayMeasure := fun i j => exteriorPart upper (w i j)
  let ε : ℝ := if upper then 1 else -1
  let k : ℤ := if upper then -1 else 3
  let Z s := kapaevAiryScaledLeftRay a ε (ρ + s)
  let p s := kapaevExteriorHalfPhase a ε (ρ + s)
  have hp : ∀ᵐ s ∂rayMeasure, p s ≠ 0 := Filter.Eventually.of_forall fun _ => exp_ne_zero _
  have hF : ∀ᵐ s ∂rayMeasure, ∀ i j, p s * F i j s =
      actualExteriorAdditiveEntry a x upper i j (actualExteriorRadius a ρ s) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    filter_upwards [(memLp_actualDividedScaledExteriorEntry h hx hZero upper i j).coeFn_toLp]
      with s hs
    have hFit : F i j = (memLp_actualDividedScaledExteriorEntry h hx hZero upper i j).toLp _ := by
      cases upper <;> rfl
    rw [hFit, hs]
    exact actualDividedScaledExteriorEntry_restore a ρ x upper i j s
  have hU : ∀ᵐ s ∂rayMeasure, 1 + Matrix.of (fun i j => U i j s) =
      actualDividedSaddleBranch a x k (Z s) := by
    have hU0 := ae_all_iff.mpr fun k => ae_all_iff.mpr fun l =>
      actualDividedFiveComponent_exterior_lowerTrace h hx hZero upper k l
    filter_upwards [hU0] with s hs
    ext k l
    exact hs k l
  have hW : ∀ᵐ s ∂rayMeasure, p s • Matrix.of (fun i j => W i j s) =
      Matrix.of (fun i j => exteriorPart upper (kapaevFiveComponentPhysicalDensity h (w i j)) s) := by
    have hW0 (i j : Fin 2) : ∀ᵐ s ∂rayMeasure,
        exteriorPart upper (kapaevFiveComponentPhysicalDensity h (w i j)) s = W i j s * p s := by
      cases upper
      · exact kapaevMixedPhysicalDensity_rayNeg_ae h (w i j).1
      · exact kapaevMixedPhysicalDensity_rayPos_ae h (w i j).1
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hW0 i))] with s hs
    ext k l
    change p s * W k l s = exteriorPart upper (kapaevFiveComponentPhysicalDensity h (w k l)) s
    rw [hs k l, mul_comm]
  have hJ : ∀ᵐ s ∂rayMeasure, ∀ i j, p s * F i j s =
      ((1 + Matrix.of (fun i j => U i j s)) * (p s • Matrix.of (fun i j => W i j s))) i j := by
    filter_upwards [hF, hU, hW, actualDividedExteriorAdditive_eq_mul_residual h hx hZero]
      with s hf hu hw hs
    intro i j
    rw [hf i j, hu, hw]
    cases upper
    · have he := congrArg (fun M : Mat2 => M i j) hs.2
      simpa [actualExteriorAdditiveEntry, actualDividedLowerExteriorAdditiveJump,
        actualExteriorRadius_eq, kapaev_lowerPhysicalRay_eq_scaled, Matrix.sub_apply, Z, k, ε,
        exteriorPart, w, x] using he
    · have he := congrArg (fun M : Mat2 => M i j) hs.1
      simpa [actualExteriorAdditiveEntry, actualDividedUpperExteriorAdditiveJump,
        actualExteriorRadius_eq, kapaev_upperPhysicalRay_eq_scaled, Matrix.sub_apply, Z, k, ε,
        exteriorPart, w, x] using he
  have hWB (i j : Fin 2) : ∀ᵐ s ∂rayMeasure, ‖W i j s‖ ≤ b := by
    cases upper
    · exact (hw i j).four.turning.negative
    · exact (hw i j).four.turning.positive
  have hEq := contourMatrixDensity_eq_add_jump_of_phase F U W hWB p hp hJ
  cases upper <;> exact congrFun (congrFun hEq i) j

end WP.Analysis.PainleveKapaevSaddleActual
