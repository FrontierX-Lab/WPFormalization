import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceNodeProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceOpenToLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionQuadratic

/-! Generic algebraic inputs for the two finite branch projections. -/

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
variable (V A B : Type) [CommRing V] [IsDomain V] [ValuationRing V] [CommRing A] [CommRing B]
    [Algebra V[X] A] [Algebra A B]

local notation "G" L:max R:max A:max B:max => L ⊗[R] (R ⊗[A] B)
local notation "x" L:max R:max => algebraMap R L (algebraMap V[X] R X)


def LineGeneric : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra V[X] R] [Algebra A R]
    [IsScalarTower V[X] A R] [IsLocalization.AtPrime R (above (residue V))]
    [Algebra V R] [IsScalarTower V V[X] R],
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra R L),
      IsLocalization (Algebra.algebraMapSubmonoid R V⁰) L ∧
      Function.Injective (algebraMap R L) ∧ IsDomain L ∧ Nonempty (Algebra ℚ L) ∧
      IsDedekindDomain (G L R A B) ∧ Algebra.FormallyUnramified (Localization.Away (x L R))
        (Localization.Away (x L R) ⊗[L] (G L R A B))

variable {V}
local notation "Z" L:max P:max d:max => L ⊗[P] NodeRing V d

def NodeGenericOver (d : V) (P A B : Type) [CommRing P] [Algebra P (NodeRing V d)]
    [CommRing A] [CommRing B] [Algebra V[X] A] [Algebra A B]
    [Algebra (NodeRing V d) B] : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra V[X] R] [Algebra A R]
    [IsScalarTower V[X] A R] [IsLocalization.AtPrime R (above (residue V))]
    [Algebra V R] [IsScalarTower V V[X] R],
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra R L) (_ : Algebra P L)
      (_ : Algebra (Z L P d) (G L R A B)),
      IsLocalization (Algebra.algebraMapSubmonoid R V⁰) L ∧
      Function.Injective (algebraMap R L) ∧ IsScalarTower L (Z L P d) (G L R A B) ∧
      Algebra.FormallyUnramified (Z L P d) (G L R A B) ∧
      ∀ z : NodeRing V d, (1 : L) ⊗ₜ[R] ((1 : R) ⊗ₜ[A] algebraMap (NodeRing V d) B z) =
        algebraMap (Z L P d) (G L R A B) (1 ⊗ₜ[P] z)

def NodeGeneric (d : V) (A B : Type) [CommRing A] [CommRing B] [Algebra V[X] A] [Algebra A B]
    [Algebra (NodeRing V d) B] : Prop :=
  let _ : Algebra V[X] (NodeRing V d) := (quadraticCoordinate d).toRingHom.toAlgebra
  NodeGenericOver d V[X] A B

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
