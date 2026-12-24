import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericConditions

/-! The original quadratic coordinates map into the localized source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {V A B R : Type} [CommRing V] [CommRing A] [CommRing B] [CommRing R]
  [Algebra V A] [Algebra V B] [Algebra V R] [Algebra A R] [Algebra A B]
  [Algebra V[X] A] [Algebra V[X] R] [Algebra V[X] B]
  [IsScalarTower V V[X] A] [IsScalarTower V V[X] R] [IsScalarTower V A B]
  [IsScalarTower V[X] A B] [IsScalarTower V[X] A R]
  {d : V} [Algebra (NodeRing V d) B] [IsScalarTower V (NodeRing V d) B]

local notation "T" => R ⊗[A] B

theorem crossing_algebra
    (hx : algebraMap (NodeRing V d) B (nodeX d + nodeY d) = algebraMap V[X] B X) :
    ∃ w : NodeRing V d →ₐ[V] (T),
      w (nodeX d + nodeY d) = algebraMap R (T) (algebraMap V[X] R X) ∧
        ∀ z, w z = (1 : R) ⊗ₜ[A] algebraMap (NodeRing V d) B z := by
  have h (t : A) : algebraMap B (T) (algebraMap A B t) = algebraMap R (T) (algebraMap A R t) := by
    rw [← IsScalarTower.algebraMap_apply A B (T),← IsScalarTower.algebraMap_apply A R (T)]
  let w : NodeRing V d →ₐ[V] (T) := {
    __ := (algebraMap B (T)).comp (algebraMap (NodeRing V d) B)
    commutes' := fun t => by
      change algebraMap B (T) (algebraMap (NodeRing V d) B (algebraMap V (NodeRing V d) t)) = _
      rw [← IsScalarTower.algebraMap_apply V (NodeRing V d) B,
        IsScalarTower.algebraMap_apply V A B,h,IsScalarTower.algebraMap_apply V R (T),
        IsScalarTower.algebraMap_apply V V[X] R,IsScalarTower.algebraMap_apply V V[X] A,
        IsScalarTower.algebraMap_apply V[X] A R] }
  refine ⟨w,?_,fun _ => rfl⟩
  change algebraMap B (T) (algebraMap (NodeRing V d) B _) = _
  rw [hx,IsScalarTower.algebraMap_apply V[X] A B,h,IsScalarTower.algebraMap_apply V[X] A R]
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
