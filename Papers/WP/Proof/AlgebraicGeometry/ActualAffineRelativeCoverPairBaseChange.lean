import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeCoverBaseChange
import Papers.WP.Proof.AlgebraicGeometry.AffineCechInvariantKernelBaseChange

/-! The actual pair overlap of the changed cover, with its original
coefficient map, agrees with scalar extension from the relative ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry

variable (A T B : Type) [CommRing A] [CommRing T] [CommRing B]
  [Algebra A T] [Algebra A B]

/-- The tensor presentation of the changed diagonal overlap is also
multiplicative in the original ring structures. -/
def affineTensorPairBaseChangeEquiv :
    T ⊗[A] (B ⊗[A] B) ≃ₐ[T] (T ⊗[A] B) ⊗[T] (T ⊗[A] B) :=
  ((Algebra.TensorProduct.tensorTensorTensorComm A A T T T B T B).trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.lid T T)
      (AlgEquiv.refl : (B ⊗[A] B) ≃ₐ[A] (B ⊗[A] B)))).symm

/-- The actual overlap comparison keeps both original pure factors. -/
@[simp]
theorem affineTensorPairBaseChangeEquiv_tmul (t : T) (x y : B) :
    affineTensorPairBaseChangeEquiv A T B (t ⊗ₜ[A] (x ⊗ₜ[A] y)) =
      (t ⊗ₜ[A] x) ⊗ₜ[T] ((1 : T) ⊗ₜ[A] y) := by
  apply (affineTensorPairBaseChangeEquiv A T B).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  simp [affineTensorPairBaseChangeEquiv]

/-- The affine extension of both original projections is the same
multiplicative comparison on the original coefficient subring. -/
theorem affineTensorPairBaseChangeEquiv_one_tmul (p : B ⊗[A] B) :
    affineTensorPairBaseChangeEquiv A T B ((1 : T) ⊗ₜ[A] p) =
      affineCechPairBaseChange A B T p := by
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    rw [affineTensorPairBaseChangeEquiv_tmul]
    simp [affineCechPairBaseChange, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

variable (R S : Type) [CommRing R] [CommRing S]
  [Algebra R S] [Algebra R A] [Algebra R B] [IsScalarTower R A B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra affineRelativeCoverBaseChangeAlgebra

local notation "SA" => S ⊗[R] A
local notation "SB" => S ⊗[R] B

/-- The actual pair overlap of the scalar-extended cover is the original
pair ring with the ground scalars extended. -/
def affineRelativePairBaseChangeEquiv :
    S ⊗[R] (B ⊗[A] B) ≃ₐ[SA] SB ⊗[SA] SB :=
  (affineRelativeCoverBaseChangeEquiv R S A (B ⊗[A] B)).symm.trans
    ((affineTensorPairBaseChangeEquiv A SA B).trans
      (Algebra.TensorProduct.congr (affineRelativeCoverBaseChangeEquiv R S A B)
        (affineRelativeCoverBaseChangeEquiv R S A B)))

/-- The literal relative base-change comparison on an original overlap tensor. -/
theorem affineRelativePairBaseChangeEquiv_tmul (s : S) (x y : B) :
    affineRelativePairBaseChangeEquiv A B R S (s ⊗ₜ[R] (x ⊗ₜ[A] y)) =
      (s ⊗ₜ[R] x) ⊗ₜ[SA] ((1 : S) ⊗ₜ[R] y) := by
  let e := affineRelativeCoverBaseChangeEquiv R S A (B ⊗[A] B)
  have h : e.symm (s ⊗ₜ[R] (x ⊗ₜ[A] y)) = (s ⊗ₜ[R] (1 : A)) ⊗ₜ[A] (x ⊗ₜ[A] y) := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rw [affineRelativeCoverBaseChangeEquiv_tmul, map_one, one_mul]
  change Algebra.TensorProduct.congr (affineRelativeCoverBaseChangeEquiv R S A B)
    (affineRelativeCoverBaseChangeEquiv R S A B)
    (affineTensorPairBaseChangeEquiv A SA B (e.symm (s ⊗ₜ[R] (x ⊗ₜ[A] y)))) = _
  rw [h, affineTensorPairBaseChangeEquiv_tmul]
  simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change (affineRelativeCoverBaseChangeEquiv R S A B ((s ⊗ₜ[R] (1 : A)) ⊗ₜ[A] x)) ⊗ₜ[SA]
    (affineRelativeCoverBaseChangeEquiv R S A B
      (((1 : S) ⊗ₜ[R] (1 : A)) ⊗ₜ[A] y)) = _
  simp only [affineRelativeCoverBaseChangeEquiv_tmul, map_one, one_mul]

/-- On every coefficient of the old pair overlap, both changes of
presentation give the same actual projection map. -/
theorem affineRelativePairBaseChangeEquiv_one_tmul (p : B ⊗[A] B) :
    affineRelativePairBaseChangeEquiv A B R S ((1 : S) ⊗ₜ[R] p) =
      Algebra.TensorProduct.congr (affineRelativeCoverBaseChangeEquiv R S A B)
        (affineRelativeCoverBaseChangeEquiv R S A B) (affineCechPairBaseChange A B SA p) := by
  let e := affineRelativeCoverBaseChangeEquiv R S A (B ⊗[A] B)
  have h : e.symm ((1 : S) ⊗ₜ[R] p) = (1 : SA) ⊗ₜ[A] p := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    change _ = e (((1 : S) ⊗ₜ[R] (1 : A)) ⊗ₜ[A] p)
    rw [affineRelativeCoverBaseChangeEquiv_tmul, map_one, one_mul]
  simp only [affineRelativePairBaseChangeEquiv, AlgEquiv.trans_apply]
  change Algebra.TensorProduct.congr (affineRelativeCoverBaseChangeEquiv R S A B)
    (affineRelativeCoverBaseChangeEquiv R S A B)
    (affineTensorPairBaseChangeEquiv A SA B (e.symm ((1 : S) ⊗ₜ[R] p))) = _
  rw [h, affineTensorPairBaseChangeEquiv_one_tmul]

/-- The changed overlap map carries the first actual projection of the cover. -/
theorem affineRelativePairBaseChangeEquiv_left (s : S) (b : B) :
    affineRelativePairBaseChangeEquiv A B R S (s ⊗ₜ[R] (b ⊗ₜ[A] (1 : B))) =
      (s ⊗ₜ[R] b) ⊗ₜ[SA] (1 : SB) :=
  affineRelativePairBaseChangeEquiv_tmul A B R S s b 1

/-- The changed overlap map carries the second actual projection of the cover. -/
theorem affineRelativePairBaseChangeEquiv_right (s : S) (b : B) :
    affineRelativePairBaseChangeEquiv A B R S (s ⊗ₜ[R] ((1 : B) ⊗ₜ[A] b)) =
      (1 : SB) ⊗ₜ[SA] (s ⊗ₜ[R] b) := by
  rw [affineRelativePairBaseChangeEquiv_tmul]
  have h : (algebraMap SA SB (s ⊗ₜ[R] (1 : A))) = s ⊗ₜ[R] (1 : B) := by
    change affineRelativeCoverBaseChangeMap R S A B (s ⊗ₜ[R] (1 : A)) = _
    rw [affineRelativeCoverBaseChangeMap_tmul, map_one]
  rw [← h, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  congr 1
  rw [Algebra.smul_def, h, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]


end WP.AlgebraicGeometry
