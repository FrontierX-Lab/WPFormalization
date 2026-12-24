import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleDensityEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCircleLowerTrace

/-! The matching-circle component of the original nonlinear density equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle ActualAiry Complex Filter Matrix MeasureTheory PainleveCauchyActual
open PainleveKapaevActual
open scoped NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

/-- On the original matching circle the actual additive density satisfies the nonlinear jump equation. -/
theorem actualDividedFiveComponent_circle_densityEquation {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) {b : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound
      (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2)) i j) b)
    (i j : Fin 2) :
    let f := actualDividedFiveComponentMatrixDensity h hx hZero
    let u := kapaevFiveComponentMatrixBoundary h false f
    let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2))
    (f i j).1.1.1 = ((w + mulKapaevFiveComponentJump u w hw) i j).1.1.1 := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let f := actualDividedFiveComponentMatrixDensity h hx hZero
  let u := kapaevFiveComponentMatrixBoundary h false f
  let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x)
  let F : ContourMatrixDensity angularMeasure := fun i j => (f i j).1.1.1
  let U : ContourMatrixDensity angularMeasure := fun i j => (u i j).1.1.1
  let W : ContourMatrixDensity angularMeasure := fun i j => (w i j).1.1.1
  have hR := mul_pos h.positiveScale h.positiveRadius
  have hF : ∀ᵐ θ ∂angularMeasure, ∀ i j, F i j θ = actualDividedCircleAdditiveJump a ρ x i j θ := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact (memLp_actualDividedCircleAdditiveJump h hx i j).coeFn_toLp
  have hU := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    actualDividedFiveComponent_circle_lowerTrace h hx hZero i j
  have hJ : ∀ᵐ θ ∂angularMeasure, ∀ i j, (1 : ℂ) * F i j θ =
      ((1 + Matrix.of (fun i j => U i j θ)) * ((1 : ℂ) • Matrix.of (fun i j => W i j θ))) i j := by
    filter_upwards [hF, hU, ae_kapaevMatchingCircleDisplacement_sector h.positiveScale hR,
      ae_kapaevMatchingCircleDisplacement_straight_sector hR,
      actualDividedCircleAdditive_eq_mul_residual h hx hZero] with θ hf hu hs hStraight hJump
    let p := kapaevMatchingCircle a (a * ρ) θ
    let v := kapaevMatchingCircleDisplacement (a * ρ) θ
    have hShift : p + 2 * (a : ℂ) = v := matchingCircle_shift a (a * ρ) θ
    obtain ⟨k, hk⟩ := (normalizedAiryDomain_iff v).mp hStraight
    have hk' : p + 2 * (a : ℂ) ∈ airyCone k := by rw [hShift]; exact hk
    have hSlit : p + 2 * (a : ℂ) ∈ slitPlane := by rw [hShift]; exact hs.1
    have hN : ‖p + 2 * (a : ℂ)‖ < 5 * a := by
      rw [hShift, norm_kapaevMatchingCircleDisplacement hR.le]
      have hA := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
      linarith only [hA, h.positiveScale]
    let B := actualDividedSaddleBranch a x (kapaevDeformedFrameIndex (spectralSector_of_airyCone k)) p
    let A := actualDividedAiryBranch a x 0 p
    have hOuter : B = A * kapaevStraightAiryMatch a v := by
      have H := actualDividedCircle_outer_eq_inner_mul h.positiveScale hx hZero hSlit hN k hk'
      rw [hShift] at H
      exact H
    have hLower : 1 + Matrix.of (fun i j => U i j θ) = B := by
      ext i j
      exact hu i j k hk'
    have hW : (1 : ℂ) • Matrix.of (fun i j => W i j θ) =
        Matrix.of (fun i j => (kapaevFiveComponentPhysicalDensity h (w i j)).1.1.1 θ) := by
      rw [one_smul]
      rfl
    intro i j
    rw [one_mul, hf i j, hLower, hW]
    have hD : actualDividedCircleAdditiveJump a ρ x i j θ = (A - B) i j := by
      unfold actualDividedCircleAdditiveJump
      rw [hOuter]
      change (A * (1 - kapaevStraightAiryMatch a v)) i j = _
      rw [mul_sub, mul_one]
    rw [hD]
    exact congrArg (fun M : Mat2 => M i j) (hJump k hk hs.1)
  have hEq := contourMatrixDensity_eq_add_jump_of_phase F U W (fun i j => (hw i j).four.turning.circle)
    (fun _ => 1) (Filter.Eventually.of_forall fun _ => one_ne_zero) hJ
  exact congrFun (congrFun hEq i) j

end WP.Analysis.PainleveKapaevSaddleActual
