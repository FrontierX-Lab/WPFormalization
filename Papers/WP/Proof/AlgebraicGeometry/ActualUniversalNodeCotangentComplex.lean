import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeNativeAdjunction
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The actual nodal hypersurface and its ordered differential basis in
the native two-term cotangent complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Algebra KaehlerDifferential MvPolynomial TensorProduct
open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := NodeTensor.CoordinateRing R a

/-- The original polynomial ambient algebra maps onto the actual nodal coordinate ring. -/
def actualUniversalNodeAmbientToCoordinate : ambientRing R →ₐ[R] A R a :=
  (actualUniversalNode_adjunctionQuotientIso R a).toAlgHom.comp
    (Ideal.Quotient.mkₐ R (relationIdeal (ambientRing R) (zEquation R a)))

private theorem aeval_node_generators :
    MvPolynomial.aeval (fun i : Fin 2 => actualUniversalNodeAmbientToCoordinate R a (MvPolynomial.X i)) =
      actualUniversalNodeAmbientToCoordinate R a := by
  apply MvPolynomial.algHom_ext
  intro i
  exact MvPolynomial.aeval_X _ _

private theorem nodeAmbientSurjective : Function.Surjective (actualUniversalNodeAmbientToCoordinate R a) :=
  (actualUniversalNode_adjunctionQuotientIso R a).surjective.comp Ideal.Quotient.mk_surjective

/-- The actual two polynomial coordinates generate the original universal
nodal algebra. -/
def actualUniversalNodeCotangentGenerators : Generators R (A R a) (Fin 2) where
  val i := actualUniversalNodeAmbientToCoordinate R a (MvPolynomial.X i)
  σ' x := (nodeAmbientSurjective R a x).choose
  aeval_val_σ' x := by
    rw [aeval_node_generators]
    exact (nodeAmbientSurjective R a x).choose_spec
  algebra := (actualUniversalNodeAmbientToCoordinate R a).toAlgebra
  algebraMap_eq := by
    rw [aeval_node_generators]
    rfl

/-- The native algebra extension presenting the original universal
node over its actual coefficient ring. -/
def actualUniversalNodeCotangentExtension : Algebra.Extension R (A R a) :=
  (actualUniversalNodeCotangentGenerators R a).toExtension

private abbrev P := actualUniversalNodeCotangentExtension R a

/-- The kernel of the original universal nodal presentation is the
ideal of its actual regular polynomial equation. -/
theorem actualUniversalNodeCotangentExtension_ker :
    (P R a).ker = relationIdeal (ambientRing R) (zEquation R a) := by
  ext x
  change (actualUniversalNode_adjunctionQuotientIso R a)
    (Ideal.Quotient.mk (relationIdeal (ambientRing R) (zEquation R a)) x) = 0 ↔ _
  rw [map_eq_zero_iff (actualUniversalNode_adjunctionQuotientIso R a)
    (actualUniversalNode_adjunctionQuotientIso R a).injective, Ideal.Quotient.eq_zero_iff_mem]

/-- The principal relation in the kernel of the actual hypersurface
presentation. -/
def actualUniversalNodeRelation : (P R a).ker :=
  ⟨zEquation R a, by
    have h : zEquation R a ∈ relationIdeal (ambientRing R) (zEquation R a) :=
      Ideal.subset_span (Set.mem_singleton _)
    change (actualUniversalNode_adjunctionQuotientIso R a)
      (Ideal.Quotient.mk (relationIdeal (ambientRing R) (zEquation R a)) (zEquation R a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]⟩

/-- The class of the true nodal hypersurface equation in \(I/I^2\). -/
def actualUniversalNodeRelationCotangent : (P R a).Cotangent :=
  Algebra.Extension.Cotangent.mk (actualUniversalNodeRelation R a)

/-- The ordered differentials of the original ambient coordinates after
extension to the actual nodal hypersurface. -/
def actualUniversalNodeCotangentBasis : Module.Basis (Fin 2) (A R a) (P R a).CotangentSpace :=
  (actualUniversalNodeCotangentGenerators R a).cotangentSpaceBasis

private theorem coordinateOfGeneratorComplex {T : Type} [CommRing T] [Algebra R T]
    (Q : Generators R T (Fin 2)) (x : Q.toExtension.ker) (i : Fin 2) :
    Q.cotangentSpaceBasis.repr (Q.toExtension.cotangentComplex (Algebra.Extension.Cotangent.mk x)) i =
      MvPolynomial.aeval Q.val (MvPolynomial.pderiv i x.val) := by
  rw [Algebra.Extension.cotangentComplex_mk]
  exact Q.cotangentSpaceBasis_repr_one_tmul x.val i

/-- The native complex on the actual quotient computes the polynomial
Jacobian before passing to the hypersurface ring. -/
theorem actualUniversalNodeCotangentComplex_coordinate (i : Fin 2) :
    (actualUniversalNodeCotangentBasis R a).repr
      ((P R a).cotangentComplex (actualUniversalNodeRelationCotangent R a)) i =
    actualUniversalNodeAmbientToCoordinate R a (MvPolynomial.pderiv i (zEquation R a)) := by
  calc
    _ = MvPolynomial.aeval (actualUniversalNodeCotangentGenerators R a).val
        (MvPolynomial.pderiv i (actualUniversalNodeRelation R a).val) :=
      coordinateOfGeneratorComplex R (actualUniversalNodeCotangentGenerators R a)
        (actualUniversalNodeRelation R a) i
    _ = _ := DFunLike.congr_fun (aeval_node_generators R a) _

/-- The first coefficient of the original Jacobian column is the second
ambient coordinate in the actual nodal hypersurface. -/
theorem actualUniversalNodeCotangentComplex_coordinate_zero :
    (actualUniversalNodeCotangentBasis R a).repr
      ((P R a).cotangentComplex (actualUniversalNodeRelationCotangent R a)) 0 =
    actualUniversalNodeAmbientToCoordinate R a (MvPolynomial.X 1) := by
  rw [actualUniversalNodeCotangentComplex_coordinate]
  simp [zEquation, MvPolynomial.pderiv_X]

/-- The second coefficient of the original Jacobian column is the first
ambient coordinate in the actual nodal hypersurface. -/
theorem actualUniversalNodeCotangentComplex_coordinate_one :
    (actualUniversalNodeCotangentBasis R a).repr
      ((P R a).cotangentComplex (actualUniversalNodeRelationCotangent R a)) 1 =
    actualUniversalNodeAmbientToCoordinate R a (MvPolynomial.X 0) := by
  rw [actualUniversalNodeCotangentComplex_coordinate]
  simp [zEquation, MvPolynomial.pderiv_X]

end WP.AlgebraicGeometry.UniversalSmoothing
