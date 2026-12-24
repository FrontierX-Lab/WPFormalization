import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeLogDifferentials
import Papers.WP.Proof.Geometry.Node.OriginalConicAdjunctionCharts

/-! Native adjunction Ext and actual logarithmic residue on the universal nodal equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

open AlgebraicGeometry CategoryTheory Polynomial KaehlerDifferential
open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := NodeTensor.CoordinateRing R a

/-- The original equation in its two-variable ambient ring, preserving the
coordinate order used for the ambient volume. -/
theorem actualUniversalNode_equation_in_ambient :
    Polynomial.Bivariate.equivMvPolynomial R (NodeTensor.equation R a) = zEquation R a := by
  simp [NodeTensor.equation, zEquation, WP.Geometry.NodeAlgebra.innerX, WP.Geometry.NodeAlgebra.outerY]

/-- The native Ext chart quotient is the literal coordinate ring of the
original universal equation. -/
def actualUniversalNode_adjunctionQuotientIso :
    quotientRing (ambientRing R) (zEquation R a) ≃ₐ[R] NodeTensor.CoordinateRing R a := by
  apply Ideal.quotientEquivAlg _ _ (Polynomial.Bivariate.equivMvPolynomial R).symm
  rw [relationIdeal, NodeTensor.equationIdeal, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun x => Ideal.span {x}) ((Polynomial.Bivariate.equivMvPolynomial R).symm_apply_eq.mpr
    (actualUniversalNode_equation_in_ambient R a).symm).symm

/-- Native Ext¹ of the actual regular local ambient nodal equation with
coefficients in the original ordered ambient two-forms. -/
abbrev actualUniversalNodeNativeAdjunction := chartExt R (zEquation R a)

/-- The true coordinate ring acts through the checked annihilation of the
equation on the native Ext group. -/
@[instance_reducible] def actualUniversalNodeNativeAdjunctionModule :
    Module (A R a) (actualUniversalNodeNativeAdjunction R a) := by
  let : Module (quotientRing (ambientRing R) (zEquation R a)) (actualUniversalNodeNativeAdjunction R a) :=
    nativeQuotientModule _ _ _ (zEquation_regular R a)
  exact Module.compHom (actualUniversalNodeNativeAdjunction R a)
    (actualUniversalNode_adjunctionQuotientIso R a).symm.toRingHom

/-- The genuine ordered ambient 2-form provides the free rank-one frame of
native adjunction Ext on the actual nodal affine scheme. -/
def actualUniversalNodeNativeAdjunctionFrame :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    A R a ≃ₗ[A R a] actualUniversalNodeNativeAdjunction R a := by
  letI := actualUniversalNodeNativeAdjunctionModule R a
  letI := nativeQuotientModule (ambientRing R) (zEquation R a) (topDifferentials R) (zEquation_regular R a)
  let e := actualUniversalNode_adjunctionQuotientIso R a
  let g : quotientRing (ambientRing R) (zEquation R a) ≃ₗ[quotientRing (ambientRing R) (zEquation R a)]
      actualUniversalNodeNativeAdjunction R a := chartExtFrameOverQuotient R (zEquation R a) (zEquation_regular R a)
  exact {
    toFun := fun z => g (e.symm z)
    invFun := fun z => e (g.symm z)
    left_inv := fun z => by
      change e (g.symm (g (e.symm z))) = z
      rw [LinearEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
    right_inv := fun z => by
      change g (e.symm (e (g.symm z))) = z
      rw [AlgEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    map_add' := fun x y => by rw [map_add, map_add]
    map_smul' := fun x y => by
      change g (e.symm (x * y)) = e.symm x • g (e.symm y)
      rw [map_mul]
      exact g.map_smul (e.symm x) (e.symm y) }

/-- The normalized frame element is the connecting class of the original
ordered ambient Kähler two-form in the native principal resolution. -/
theorem actualUniversalNodeNativeAdjunctionFrame_one :
    (actualUniversalNodeNativeAdjunctionFrame R a) 1 =
      connecting (ambientRing R) (zEquation R a) (topDifferentials R) (zEquation_regular R a) (volume R) := by
  change chartExtFrame R (zEquation R a) (zEquation_regular R a)
    ((actualUniversalNode_adjunctionQuotientIso R a).symm 1) = _
  rw [map_one]
  change chartExtFrame R (zEquation R a) (zEquation_regular R a)
    (Ideal.Quotient.mk _ 1) = _
  rw [chartExtFrame_mk, one_smul]

private abbrev L := NodeTensor.SmoothOverlap R a
private abbrev Ωₗ := Ω[L R a⁄R]
private def toOverlap : A R a →+* L R a :=
  (inferInstance : Algebra (A R a) (L R a)).algebraMap

private def leftResidue : Ωₗ R a :=
  (↑((nodeOverlapXUnit R a)⁻¹) : L R a) • D R (L R a) (nodeOverlapXUnit R a : L R a)

private def rightResidue : Ωₗ R a :=
  -((↑((nodeOverlapYUnit R a)⁻¹) : L R a) • D R (L R a) (nodeOverlapYUnit R a : L R a))

private def residueAlong {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    (φ : A R a →+* B) (η : M) :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualUniversalNodeNativeAdjunction R a →ₛₗ[φ] M := by
  letI := actualUniversalNodeNativeAdjunctionModule R a
  let e := actualUniversalNodeNativeAdjunctionFrame R a
  exact {
    toFun := fun q => φ (e.symm q) • η
    map_add' := fun x y => by
      rw [e.symm.map_add, φ.map_add, add_smul]
    map_smul' := fun x y => by
      rw [e.symm.map_smul]
      change φ (x * e.symm y) • η = φ x • (φ (e.symm y) • η)
      rw [φ.map_mul, mul_smul] }

/-- The actual residue assignment from native adjunction Ext sends the ambient
frame to dx/x on the common smooth overlap. -/
def actualUniversalNodeNativeAdjunction_residueX :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualUniversalNodeNativeAdjunction R a →ₛₗ[toOverlap R a] Ωₗ R a :=
  residueAlong R a (toOverlap R a) (leftResidue R a)

/-- The corresponding original second coordinate reads the same adjunction
frame as -dy/y on the common smooth overlap. -/
def actualUniversalNodeNativeAdjunction_residueY :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualUniversalNodeNativeAdjunction R a →ₛₗ[toOverlap R a] Ωₗ R a :=
  residueAlong R a (toOverlap R a) (rightResidue R a)

/-- The actual ambient Ext residue agrees as a whole map in both original
nodal coordinates on the genuine common smooth overlap. -/
theorem actualUniversalNodeNativeAdjunction_residue_eq :
    actualUniversalNodeNativeAdjunction_residueX R a = actualUniversalNodeNativeAdjunction_residueY R a :=
  congrArg (residueAlong R a (toOverlap R a)) (nodeOverlap_logDifferential_eq R a)

/-- This common map has the actual normalized logarithmic generator. -/
theorem actualUniversalNodeNativeAdjunction_residueX_generator :
    actualUniversalNodeNativeAdjunction_residueX R a (connecting (ambientRing R) (zEquation R a)
      (topDifferentials R) (zEquation_regular R a) (volume R)) =
      (↑((nodeOverlapXUnit R a)⁻¹) : L R a) • D R (L R a) (nodeOverlapXUnit R a : L R a) := by
  rw [← actualUniversalNodeNativeAdjunctionFrame_one R a]
  change toOverlap R a ((actualUniversalNodeNativeAdjunctionFrame R a).symm
    ((actualUniversalNodeNativeAdjunctionFrame R a) 1)) • leftResidue R a = _
  rw [LinearEquiv.symm_apply_apply, map_one, one_smul]
  rfl

end WP.AlgebraicGeometry.UniversalSmoothing
