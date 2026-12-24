import Papers.WP.Proof.Geometry.ParabolicRoot
import Papers.WP.Proof.Geometry.SmallDisplacementCommute

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification
open HyperbolicMargulis HyperbolicCollar

/-- The literal group conjugation equivalence to the already constructed
actual subgroup in the SL frame P. -/
def toFrameEquiv (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) : Γ ≃* conjugatedGroup Γ P where
  toFun A := ⟨inFrame P A,inFrame_mem Γ P A A.property⟩
  invFun B := conjugatedGroupToOriginal Γ P B
  left_inv A := by
    apply Subtype.ext
    change P * (P⁻¹ * (A : SL(2, ℝ)) * P) * P⁻¹ = (A : SL(2, ℝ))
    group
  right_inv B := by
    apply Subtype.ext
    change P⁻¹ * (P * (B : SL(2, ℝ)) * P⁻¹) * P = (B : SL(2, ℝ))
    group
  map_mul' A B := by
    apply Subtype.ext
    change P⁻¹ * ((A : SL(2, ℝ)) * (B : SL(2, ℝ))) * P =
      (P⁻¹ * (A : SL(2, ℝ)) * P) * (P⁻¹ * (B : SL(2, ℝ)) * P)
    group

@[simp] theorem toFrameEquiv_coe (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (A : Γ) :
    ((toFrameEquiv Γ P A : conjugatedGroup Γ P) : SL(2, ℝ)) = inFrame P A := rfl

@[simp] theorem toFrameEquiv_symm_coe (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ))
    (B : conjugatedGroup Γ P) :
    ((toFrameEquiv Γ P).symm B : SL(2, ℝ)) = P * (B : SL(2, ℝ)) * P⁻¹ := rfl

/-- The actual original deck action in this frame, without replacing the
underlying original quotient surface or assuming a cusp coordinate chart. -/
theorem original_action_in_frame (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ))
    (B : conjugatedGroup Γ P) (z : ℍ) :
    (((toFrameEquiv Γ P).symm B : Γ) : SL(2, ℝ)) • (P • z) =
      P • ((B : SL(2, ℝ)) • z) := by
  rw [toFrameEquiv_symm_coe]
  simp only [mul_smul,inv_smul_smul]

end WP.Geometry.HyperbolicCusps
