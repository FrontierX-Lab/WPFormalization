import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCanonicalAffineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCanonicalAffineBaseChange

/-! The two actual affine canonical presentations commute with arbitrary
relative base change, with the same normalization of the fundamental map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry KaehlerDifferential TensorProduct
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (L : ActualRelativeAffineCanonicalLine R A) (S : Type) [CommRing S] [Algebra R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "SA" => S ⊗[R] A

/-- Choose the actual scalar extension of the same smooth or nodal presentation. -/
def affineBaseChange : ActualRelativeAffineCanonicalLine S SA := by
  cases L with
  | smooth h => exact smoothBaseChange (S := S) (B := SA) h
  | @nodal C B _ _ _ _ _ _ _ c => exact nodalBaseChange (A := A) c S

/-- The actual affine coefficient module commutes with scalar extension. -/
def affineBaseChangeCoefficient :
    SA ⊗[A] L.coefficientModule ≃ₗ[SA] (L.affineBaseChange S).coefficientModule := by
  cases L with
  | smooth h => exact smoothBaseChangeCoefficient (S := S) (B := SA) h
  | @nodal C B _ _ _ _ _ _ _ c => exact nodalBaseChangeCoefficient (A := A) c S

/-- In both presentations the actual changed fundamental map reads the
extension of the same original relative derivation on its generators. -/
theorem affineBaseChangeCoefficient_fundamental (t : SA) (a : A) :
    L.affineBaseChangeCoefficient S (t ⊗ₜ[A] L.fundamental (D R A a)) =
      t • (L.affineBaseChange S).fundamental (D S SA (algebraMap A SA a)) := by
  cases L with
  | smooth h => exact smoothBaseChangeCoefficient_fundamental (S := S) h t a
  | @nodal C B _ _ _ _ _ _ _ c =>
    let N := ActualRelativeAffineCanonicalLine.nodal (R := R) (A := A) C B c
    let e := nodalBaseChangeCoefficient (A := A) c S
    change e (t ⊗ₜ[A] N.fundamental (D R A a)) =
      t • (nodalBaseChange (A := A) c S).fundamental (D S SA (algebraMap A SA a))
    rw [show t ⊗ₜ[A] N.fundamental (D R A a) =
      t • ((1 : SA) ⊗ₜ[A] N.fundamental (D R A a)) by simp [TensorProduct.smul_tmul'], map_smul]
    exact congrArg (t • ·) (nodalBaseChangeCoefficient_fundamental (A := A) c S a)

/-- The sheaf of the original affine canonical coefficients pulls back to
the actual changed affine canonical line. -/
def affineBaseChangeIso :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A SA)))).obj L.sheaf ≅
      (L.affineBaseChange S).sheaf := by
  cases L with
  | smooth h => exact smoothBaseChangeIso (S := S) (B := SA) h
  | @nodal C B _ _ _ _ _ _ _ c => exact nodalBaseChangeIso (A := A) c S

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
