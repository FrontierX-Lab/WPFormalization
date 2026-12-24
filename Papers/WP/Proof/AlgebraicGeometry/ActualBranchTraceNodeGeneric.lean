import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceGenericTensor
/-! Restriction of the generic cover in the quadratic target chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct Polynomial IsLocalRing
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

attribute [local instance] Algebra.TensorProduct.rightAlgebra


open IntegralCover WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent

variable {V A U B : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [CommRing U] [CommRing B]
    [Algebra V A] [Algebra V[X] A] [IsScalarTower V V[X] A]
    [Algebra A U] [IsLocalization (Algebra.algebraMapSubmonoid A V⁰) U]
    [Algebra A B] (p : V[X]) [IsLocalization.Away p A] (hp : IsUnit (p.eval 0))

local notation "origCover" => U ⊗[A] B

include hp

set_option maxHeartbeats 1800000 in
-- A separate coefficient ring allows the prescribed parameter action on the node.
theorem node_generic_over {P : Type} [CommRing P] [Algebra P U] (d : V)
    [Algebra P (NodeRing V d)] [Algebra (NodeRing V d) B]
    [Algebra (U ⊗[P] NodeRing V d) (origCover)]
    [IsScalarTower U (U ⊗[P] NodeRing V d) (origCover)]
    [Algebra.FormallyUnramified (U ⊗[P] NodeRing V d) (origCover)]
    (hw : ∀ z : NodeRing V d, (1 : U) ⊗ₜ[A] algebraMap (NodeRing V d) B z =
        algebraMap (U ⊗[P] NodeRing V d) (origCover) (1 ⊗ₜ[P] z)) :
    NodeGenericOver d P A B := by
  intro R _ _ _ _ _ _ _ _
  let L := R ⊗[A] U
  let G := L ⊗[R] (R ⊗[A] B)
  obtain ⟨hl,hj,hd,M,hM,hm⟩ := generic_base (A := A) (R := R) (U := U) p hp
  obtain ⟨j,hj',hg,hb⟩ := generic_change (A := A) (R := R) (B := B) (S := L) M
  let a : Algebra P L := .compHom _ (algebraMap P U)
  let _ : IsScalarTower P U L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨b,ht,hu,he⟩ := unramified_tensor (P := P) (W := NodeRing V d)
    (D := origCover) (H := G) (S := L) M
  refine ⟨L,inferInstance,inferInstance,a,b,hl,hj,ht,hu,fun z => ?_⟩
  rw [he,← hw,hb]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
