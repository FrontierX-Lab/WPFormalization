import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePrincipalOpenTensor

/-! The source factor of the actual principal-open tensor computation
is restriction of original source functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (U : Y.Opens) (hU : IsAffineOpen U) (r : Γ(Y, U))

private abbrev A := Γ(Y, U)
private abbrev B := Γ(X, f ⁻¹ᵁ U)
private abbrev S := Localization.Away r
private abbrev T := Γ(X, f ⁻¹ᵁ Y.basicOpen r)
private abbrev hWV := f.preimage_mono (Y.basicOpen_le r)

set_option maxHeartbeats 1400000 in
-- Read the second inclusion of the original source/target pushout square.
/-- The coefficient of the original source open restricts along the
literal source structure-sheaf map in the tensor comparison. -/
theorem actualFinitePrincipalOpenTensorEquiv_source (b : B f U) :
    letI := (f.app U).hom.toAlgebra
    letI := actualFinitePrincipalOpenAlgebra f U hU r
    actualFinitePrincipalOpenTensorEquiv f U hU r ((1 : S U r) ⊗ₜ[A U] b) =
      (X.presheaf.map (homOfLE (hWV f U r)).op) b := by
  let := (f.app U).hom.toAlgebra
  let := actualFinitePrincipalOpenAlgebra f U hU r
  unfold actualFinitePrincipalOpenTensorEquiv
  exact congrArg (fun g : B f U ⟶ T f U r => g b)
    ((CommRingCat.isPushout_tensorProduct (A U) (S U r) (B f U)).inr_isoIsPushout_hom _ _ _)

end WP.AlgebraicGeometry.MarkedCurves
