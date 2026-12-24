import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeSumQuadratic
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeSumResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAdjunctionDual
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The original universal node's native adjunction group is the actual
finite relative dual under the sum of the two branch coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry Polynomial WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt
open WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := CoordinateRing R a
private abbrev B := AdjoinRoot (actualUniversalNodeSumEquation R a)
private abbrev E := actualUniversalNodeNativeAdjunction R a

/-- The actual target coordinate acts on the original node through (x+y). -/
@[instance_reducible]
def actualUniversalNodeSumAlgebra : Algebra (Polynomial R) (A R a) :=
  (actualUniversalNodeSumCoordinate R a).toAlgebra


/-- The original nodal ring with scalar action from its literal sum projection. -/
def actualUniversalNodeSumCoordinateModule : ModuleCat (Polynomial R) :=
  @ModuleCat.of (Polynomial R) _ (A R a) _
    (Module.compHom (A R a) (actualUniversalNodeSumCoordinate R a))

private theorem sumScalar (t : Polynomial R) (z : actualUniversalNodeSumCoordinateModule R a) :
    (show A R a from t • z) = actualUniversalNodeSumCoordinate R a t * (show A R a from z) :=
  rfl

/-- The finite free coordinates of the actual nodal sum projection are
the regular monic remainder coordinates. -/
def actualUniversalNodeSumQuadraticLinearEquiv :
    actualUniversalNodeSumCoordinateModule R a ≃ₗ[Polynomial R] B R a := by
  let e := actualUniversalNodeSumQuadraticEquiv R a
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro t z
  change e (show A R a from (t • z : actualUniversalNodeSumCoordinateModule R a)) =
    t • e (show A R a from z)
  rw [sumScalar, Algebra.smul_def, map_mul, actualUniversalNodeSumQuadraticEquiv_ground]

/-- The scalar comparison is the same literal nodal ring equivalence. -/
theorem actualUniversalNodeSumQuadraticLinearEquiv_apply
    (z : actualUniversalNodeSumCoordinateModule R a) :
    actualUniversalNodeSumQuadraticLinearEquiv R a z = actualUniversalNodeSumQuadraticEquiv R a z :=
  rfl

/-- The original sum projection has a finite free affine coordinate algebra. -/
theorem actualUniversalNodeSum_finiteFree :
    Module.Finite (Polynomial R) (actualUniversalNodeSumCoordinateModule R a) ∧
      Module.Free (Polynomial R) (actualUniversalNodeSumCoordinateModule R a) := by
  let b := AdjoinRoot.powerBasisAux' (actualUniversalNodeSumEquation_monic R a)
  let c := b.map (actualUniversalNodeSumQuadraticLinearEquiv R a).symm
  exact ⟨Module.Finite.of_basis c, Module.Free.of_basis c⟩

/-- The affine morphism given by the sum coordinate of the original
universal node is finite. -/
theorem actualUniversalNodeSum_projection_finite :
    IsFinite (Spec.map (CommRingCat.ofHom (actualUniversalNodeSumCoordinate R a))) := by
  let : Algebra (Polynomial R) (A R a) := actualUniversalNodeSumAlgebra R a
  exact (IsFinite.SpecMap_iff _).mpr
    (show (algebraMap (Polynomial R) (A R a)).Finite from
      RingHom.finite_algebraMap.mpr (actualUniversalNodeSum_finiteFree R a).1)

/-- The original native adjunction group with the scalar action
inherited through the literal nodal sum projection. -/
def actualUniversalNodeNativeAdjunctionSumModule : ModuleCat (Polynomial R) := by
  let : Module (A R a) (E R a) := actualUniversalNodeNativeAdjunctionModule R a
  exact @ModuleCat.of (Polynomial R) _ (E R a) _
    (Module.compHom (E R a) (actualUniversalNodeSumCoordinate R a))

private def sumFrame :
    actualUniversalNodeNativeAdjunctionSumModule R a ≃ₗ[Polynomial R]
      actualUniversalNodeSumCoordinateModule R a := by
  let : Module (A R a) (E R a) := actualUniversalNodeNativeAdjunctionModule R a
  let F := actualUniversalNodeNativeAdjunctionFrame R a
  refine { F.symm.toAddEquiv with map_smul' := ?_ }
  intro t z
  exact F.symm.map_smul (actualUniversalNodeSumCoordinate R a t) z

variable [Nontrivial R]

/-- The original native node adjunction is the finite dual under the actual
sum projection, using its original ambient two-form frame. -/
def actualUniversalNodeNativeAdjunction_sumDual :
    actualUniversalNodeNativeAdjunctionSumModule R a ≃ₗ[Polynomial R]
      Module.Dual (Polynomial R) (actualUniversalNodeSumCoordinateModule R a) := by
  let e := actualUniversalNodeSumQuadraticLinearEquiv R a
  exact (sumFrame R a).trans
    (e.trans ((actualMonogenicDualizingEquiv (actualUniversalNodeSumEquation_monic R a)).trans
      (LinearEquiv.arrowCongr e.symm (LinearEquiv.refl _ _))))

set_option maxHeartbeats 750000 in
-- The original genuine quotient frame is compared with its original residue generator.
/-- The true ordered node Ext generator evaluates as the top monic
remainder of the original first-coordinate presentation. -/
theorem actualUniversalNodeNativeAdjunction_sumDual_generator
    (z : actualUniversalNodeSumCoordinateModule R a) :
    actualUniversalNodeNativeAdjunction_sumDual R a
      (connecting (ambientRing R) (zEquation R a) (topDifferentials R)
        (zEquation_regular R a) (volume R)) z =
      actualMonogenicDualizingFunctional (actualUniversalNodeSumEquation_monic R a)
        (actualUniversalNodeSumQuadraticEquiv R a z) := by
  let : Module (A R a) (E R a) := actualUniversalNodeNativeAdjunctionModule R a
  let e := actualUniversalNodeSumQuadraticLinearEquiv R a
  rw [← actualUniversalNodeNativeAdjunctionFrame_one R a]
  change actualMonogenicDualizingEquiv (actualUniversalNodeSumEquation_monic R a)
      (e ((actualUniversalNodeNativeAdjunctionFrame R a).symm
        ((actualUniversalNodeNativeAdjunctionFrame R a) 1))) (e z) = _
  rw [LinearEquiv.symm_apply_apply]
  have he : e (show actualUniversalNodeSumCoordinateModule R a from (1 : A R a)) = 1 := by
    dsimp only [e]
    rw [actualUniversalNodeSumQuadraticLinearEquiv_apply]
    exact (actualUniversalNodeSumQuadraticEquiv R a).map_one
  rw [he, actualMonogenicDualizingEquiv_apply, one_mul]
  exact congrArg _ (actualUniversalNodeSumQuadraticLinearEquiv_apply R a z)

end WP.AlgebraicGeometry.UniversalSmoothing
