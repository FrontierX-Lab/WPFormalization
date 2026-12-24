import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalLambdaReadout

/-! Two local calculations in the physical lambda comparison in
Penner, <https://doi.org/10.4310/jdg/1214448257>, Appendix A.
-/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups

namespace WP.V5.Brownian.BC

private theorem actual_origin_lambda_at_infinity (A B : SL(2, ℝ)) (hA : A 1 0 = 0) :
    actualOriginPhysicalLambda A B = |A 1 1| * |B 1 0| := by
  simp [actualOriginPhysicalLambda,hA,abs_mul]

private theorem actual_origin_lambda_between_finite (A B : SL(2, ℝ)) (a b : ℝ) (h : a < b)
    (hA : A 1 1 = -a * A 1 0) (hB : B 1 1 = -b * B 1 0) :
    actualOriginPhysicalLambda A B = |A 1 0| * |B 1 0| * (b-a) := by
  unfold actualOriginPhysicalLambda
  rw [hA,hB,show A 1 0 * (-b * B 1 0) - (-a * A 1 0) * B 1 0 =
    (A 1 0 * B 1 0) * (-(b-a)) by ring,abs_mul,abs_mul,abs_neg,abs_of_pos (sub_pos.mpr h)]

/-- Ptolemy for the actual physical lower-row lambdas in an oriented
quadrilateral, normalized to corners infinity and three increasing real coordinates. -/
theorem actual_origin_physical_ptolemy_in_frame (A B C D : SL(2, ℝ)) (b c d : ℝ)
    (hbc : b < c) (hcd : c < d) (hA : A 1 0 = 0)
    (hB : B 1 1 = -b * B 1 0) (hC : C 1 1 = -c * C 1 0) (hD : D 1 1 = -d * D 1 0) :
    actualOriginPhysicalLambda A C * actualOriginPhysicalLambda B D =
      actualOriginPhysicalLambda A B * actualOriginPhysicalLambda C D +
        actualOriginPhysicalLambda A D * actualOriginPhysicalLambda B C := by
  rw [actual_origin_lambda_at_infinity A C hA,actual_origin_lambda_at_infinity A B hA,
    actual_origin_lambda_at_infinity A D hA,actual_origin_lambda_between_finite B D b d
      (hbc.trans hcd) hB hD,actual_origin_lambda_between_finite C D c d hcd hC hD,
    actual_origin_lambda_between_finite B C b c hbc hB hC]
  ring

/-- The local coefficient in the pinched double calculation is one half.
The four variables on each side are the products of opposite lambda
lengths in the two adjacent quadrilaterals from Penner's Figure A2. -/
theorem actual_origin_penner_pinch_triangle_coefficient
    (acL bdL efL bgL acR bdR efR bgR : ℝ)
    (hA : bdL * acR - bdR * acL ≠ 0) (hE : efL * bgR - efR * bgL ≠ 0) :
    let ξL := acL+bdL
    let ξR := acR+bdR
    let ηL := bgL+efL
    let ηR := bgR+efR
    let dA := bdL*acR-bdR*acL
    let dE := efL*bgR-efR*bgL
    let N := ηL*ξL*(acR*efR)-ηR*ξR*(acL*efL)-efR*ηL*dA+acR*ξL*dE
    N / (2*dA*dE) = (1 : ℝ)/2 := by
  dsimp only
  have hD := mul_ne_zero hA hE
  have hEq :
      (bgL+efL)*(acL+bdL)*(acR*efR)-(bgR+efR)*(acR+bdR)*(acL*efL) -
          efR*(bgL+efL)*(bdL*acR-bdR*acL)+acR*(acL+bdL)*(efL*bgR-efR*bgL) =
        (bdL*acR-bdR*acL)*(efL*bgR-efR*bgL) := by ring
  rw [hEq]
  have hDen :
      2 * (bdL*acR-bdR*acL) * (efL*bgR-efR*bgL) =
        2 * ((bdL*acR-bdR*acL) * (efL*bgR-efR*bgL)) := by ring
  rw [hDen,mul_comm (2 : ℝ),div_mul_eq_div_div,div_self hD]

end WP.V5.Brownian.BC
