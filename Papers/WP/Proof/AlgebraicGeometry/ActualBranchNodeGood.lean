import Papers.WP.Proof.AlgebraicGeometry.ActualBranchLineGood
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchQuadraticCoordinates

/-! Both branches and a nodal neighbourhood above the quadratic projection. -/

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

open scoped nonZeroDivisors TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {V A B U : Type} [CommRing V] [IsDomain V] [ValuationRing V] [CommRing A] [CommRing B]
    [CommRing U] [Algebra V[X] A] [Algebra A B] [Algebra A U]

local notation "k" => ResidueField V
local notation "D" => U ⊗[A] B
local notation "x₀" => algebraMap (Polynomial (k)) U X
local notation "R₀" => Localization.AtPrime (above (residue V))
local notation "S₀" => Localization.AtPrime (centre (k))

variable [CharZero (ResidueField V)] [IsAlgClosed (ResidueField V)] [Algebra (ResidueField V) U]
    [Algebra (Polynomial (ResidueField V)) U]
    [IsScalarTower (ResidueField V) (Polynomial (ResidueField V)) U]
    [Module.Finite A B] [Algebra.HasGoingDown A B]
    [_root_.IsReduced (U ⊗[A] B)] [_root_.IsReduced B] (p : V[X]) [IsLocalization.Away p A]
    [IsLocalization.Away (p.map (residue V)) U]
    (hp : IsUnit (p.eval 0)) (hu : Function.Surjective (algebraMap A U))
    (he : ∀ a : V[X], algebraMap A U (algebraMap V[X] A a) =
      algebraMap (Polynomial (ResidueField V)) U (a.map (residue V)))

include hp hu he


variable [Algebra V A] [Algebra V B] [Algebra V[X] B] [IsScalarTower V V[X] A]
    [IsScalarTower V A B] [IsScalarTower V[X] A B]

theorem node_good_over {d : V} (hd : d ∈ maximalIdeal V)
    [Algebra (NodeRing V d) B] [IsScalarTower V (NodeRing V d) B]
    (hx : algebraMap (NodeRing V d) B (nodeX d + nodeY d) = algebraMap V[X] B X)
    {P : Type} [CommRing P] [Algebra V P] [Algebra P (NodeRing V d)]
    [IsScalarTower V P (NodeRing V d)]
    (x : P) (hx' : algebraMap P (NodeRing V d) x = nodeX d + nodeY d)
    (h : NodeGenericOver d P A B)
    (ht : ∀ v : (D) →ₐ[k] (k), v (algebraMap U (D) (x₀)) = 0 →
      TwoBranches (RingHom.ker v.toRingHom))
    (v : (D) →ₐ[k] (k)) (hv : v (algebraMap U (D) (x₀)) = 0) :
    Good (Spec.algebraMap (k) (D)) (rational v) := by
  let R := R₀
  let S := S₀
  let _ : IsLocalization.Away (p.map (algebraMap V (k))) U :=
    inferInstanceAs (IsLocalization.Away (p.map (residue V)) U)
  let _ : IsLocalization.AtPrime R (above (algebraMap V (k))) :=
    inferInstanceAs (IsLocalization.AtPrime R (above (residue V)))
  obtain ⟨a,u,j,f,ha,hu',hj,hf,hs⟩ :=
    open_to_local (R := R) (S := S) («k» := k) p he hp residue_surjective
  let _ : IsScalarTower (k) U S := IsScalarTower.of_algebraMap_eq fun t => by
    rw [IsScalarTower.algebraMap_apply (k) (Polynomial (k)) U,
      ← IsScalarTower.algebraMap_apply (Polynomial (k)) U S]
    exact IsScalarTower.algebraMap_apply (k) (Polynomial (k)) S _
  have hk : RingHom.ker (residue V) = maximalIdeal V := Ideal.mk_ker
  obtain ⟨L,_,_,_,_,_,hi,_,_,hg⟩ := h R
  obtain ⟨w,hw,hg'⟩ := crossing_algebra (A := A) (R := R) hx
  apply crossing_projection (residue V) p hp residue_surjective hk hs hi hu d hd
    x hx' w hw _ ht v hv
  rw [hg']
  exact hg _

theorem node_good {d : V} (hd : d ∈ maximalIdeal V)
    [Algebra (NodeRing V d) B] [IsScalarTower V (NodeRing V d) B]
    (hx : algebraMap (NodeRing V d) B (nodeX d + nodeY d) = algebraMap V[X] B X)
    (h : NodeGeneric d A B)
    (ht : ∀ v : (D) →ₐ[k] (k), v (algebraMap U (D) (x₀)) = 0 →
      TwoBranches (RingHom.ker v.toRingHom))
    (v : (D) →ₐ[k] (k)) (hv : v (algebraMap U (D) (x₀)) = 0) :
    Good (Spec.algebraMap (k) (D)) (rational v) := by
  let i : Algebra V[X] (NodeRing V d) := (quadraticCoordinate d).toRingHom.toAlgebra
  let _ := i.toSMul
  let _ : IsScalarTower V V[X] (NodeRing V d) :=
    by
      apply IsScalarTower.of_algebraMap_eq
      intro t
      exact ((quadraticCoordinate d).commutes t).symm
  exact node_good_over p hp hu he hd hx (X : V[X]) (aeval_X _) h ht v hv
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
