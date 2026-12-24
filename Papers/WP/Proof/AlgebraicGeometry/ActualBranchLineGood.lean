import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericConditions
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNodeCentre

/-! A smooth point of the closed source from the generic unramified projection. -/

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


theorem line_good (h : LineGeneric V A B) (v : (D) →ₐ[k] (k))
    (hv : v (algebraMap U (D) (x₀)) = 0) :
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
  obtain ⟨L,_,_,_,hi,_,⟨_⟩,_,_⟩ := h R
  exact marked_projection (residue V) p hp residue_surjective hk hs hi hu v hv
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
