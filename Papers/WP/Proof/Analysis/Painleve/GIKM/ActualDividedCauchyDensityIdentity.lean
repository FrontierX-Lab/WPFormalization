import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedStraightCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCauchyIdentity

/-! The original divided frame is reconstructed by its five-component L² density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Complex Matrix MeasureTheory Set PainleveCauchyActual PainleveKapaevActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- The analytic operator uses exactly the five oriented Cauchy terms of the divided frame. -/
theorem actualDividedCauchySum_eq_density {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (i j : Fin 2) (z : ℂ) :
    actualDividedCauchySum a ρ x i j z =
      kapaevFiveComponentCauchy a ρ (actualDividedFiveComponentDensity h hx hZero i j) z := by
  let f := actualDividedFiveComponentDensity h hx hZero i j
  let C := offContourCauchyIntegral angularMeasure (kapaevMatchingCircle a (a * ρ))
      (fun t => ((↑(a * ρ) : ℂ) * fourier 1 t) * f.1.1.1 t) z
  let E (ε : ℝ) (g : CauchyHalfRayL2) := offContourCauchyIntegral rayMeasure
      (fun s => kapaevAiryScaledLeftRay a ε (ρ + s))
      (fun s => ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) *
        (kapaevExteriorHalfPhase a ε (ρ + s) * g s)) z
  let S := offContourCauchyIntegral volume (saddleContour a)
      (fun s => (saddleContourDeriv a s * kapaevSaddleHalfPhase a s) * f.1.2 s) z
  let P := kapaevPositiveTailCauchy a ρ f.2 z
  have hC : actualDividedCircleCauchy a ρ x i j z = C := by
    unfold actualDividedCircleCauchy physicalCircleCauchy C offContourCauchyIntegral
    apply integral_congr_ae
    filter_upwards [(memLp_actualDividedCircleAdditiveJump h hx i j).coeFn_toLp] with t ht
    change _ / (kapaevMatchingCircle a (a * ρ) t - z) =
      ((↑(a * ρ) : ℂ) * fourier 1 t *
        (((memLp_actualDividedCircleAdditiveJump h hx i j).toLp _) t)) /
        (kapaevMatchingCircle a (a * ρ) t - z)
    rw [ht]
    congr 1
    unfold circleCauchyPoint
    ring
  have hU : actualDividedExteriorCauchy a ρ x true i j z = cauchyFactor⁻¹ * E 1 f.1.1.2.1 :=
    actualDividedExteriorCauchy_eq_factored h hx hZero true i j z
  have hL : actualDividedExteriorCauchy a ρ x false i j z = cauchyFactor⁻¹ * E (-1) f.1.1.2.2 :=
    actualDividedExteriorCauchy_eq_factored h hx hZero false i j z
  have hS : actualDividedSaddleCauchy a x i j z = cauchyFactor⁻¹ * S := by
    unfold actualDividedSaddleCauchy S offContourCauchyIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards [(memLp_actualDividedSaddleFactoredEntry h.positiveScale hx hZero i j).coeFn_toLp]
      with s hs
    change _ = ((saddleContourDeriv a s * kapaevSaddleHalfPhase a s) *
      (((memLp_actualDividedSaddleFactoredEntry h.positiveScale hx hZero i j).toLp _) s)) /
      (saddleContour a s - z)
    rw [hs, mul_assoc, actualDividedSaddleFactoredEntry_restore]
  have hP : actualDividedPositiveSegmentCauchy a ρ x i j z = P :=
    actualDividedPositiveSegmentCauchy_eq_factored h hx i j z
  change actualDividedCauchySum a ρ x i j z =
    C + cauchyFactor⁻¹ * (E 1 f.1.1.2.1 + E (-1) f.1.1.2.2 + S) + P
  simp only [actualDividedCauchySum, Fin.sum_univ_succ, Fin.sum_univ_zero,
    actualDividedCauchyComponent, Matrix.cons_val_zero, Matrix.cons_val_succ, hC, hU, hL, hS, hP]
  ring

/-- The actual divided matrix is reconstructed by the same analytic operator as its boundary equation. -/
theorem eq_actualDividedCorrection_identity_add_density {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2) :
    EqOn (fun z => actualKapaevDeformedCorrection a ρ (-6 * (a : ℂ) ^ 2) z i j)
      (fun z => (1 : Mat2) i j +
        kapaevFiveComponentCauchy a ρ (actualDividedFiveComponentDensity h hx hZero i j) z)
      (actualDividedOffSupport a ρ) := by
  intro z hz
  exact (eq_actualDividedCorrection_identity_add_Cauchy h hx hZero i j hz).trans
    (congrArg ((1 : Mat2) i j + ·) (actualDividedCauchySum_eq_density h hx hZero i j z))

end WP.Analysis.PainleveKapaevSaddleActual
