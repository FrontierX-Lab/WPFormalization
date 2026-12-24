import Papers.WP.Proof.Geometry.Node.NodeBaseChangeEquivalence
import Papers.WP.Proof.Geometry.Node.NodeSmoothingScheme
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual categorical zero fibre of the same XY affine scheme morphism
is the spectrum of the unchanged ordinary-node coordinate ring.
-/
noncomputable section
namespace WP.Geometry.NodeBaseChange
open Polynomial NodeAlgebra NodeSmoothing AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial.Bivariate TensorProduct WP.Geometry.NodeBaseChange

variable (K : Type*) [Field K]

def originMorphism : Spec (CommRingCat.of K) ⟶ parameterScheme K :=
  Spec.map (CommRingCat.ofHom (atOrigin K).toRingHom)

/-- This object is the categorical pullback, not an independently named quotient. -/
abbrev SchemeZeroFiber : Scheme := pullback (smoothingMorphism K) (originMorphism K)

def pullbackTensorIso : SchemeZeroFiber K ≅ Spec (CommRingCat.of (ZeroBaseChange K)) :=
  AlgebraicGeometry.pullbackSpecIso K[X] K[X][Y] K

def tensorNodeSpecIso :
    Spec (CommRingCat.of (ZeroBaseChange K)) ≅ Spec (CommRingCat.of (CoordinateRing K)) :=
  Scheme.Spec.mapIso (baseChangeEquiv K).symm.toRingEquiv.toCommRingCatIso.op

def schemeZeroFiberNodeIso : SchemeZeroFiber K ≅ Spec (CommRingCat.of (CoordinateRing K)) :=
  pullbackTensorIso K ≪≫ tensorNodeSpecIso K

theorem pullbackTensorIso_inv_fst :
    (pullbackTensorIso K).inv ≫ pullback.fst (smoothingMorphism K) (originMorphism K) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : K[X][Y] →+* ZeroBaseChange K)) :=
  AlgebraicGeometry.pullbackSpecIso_inv_fst K[X] K[X][Y] K

theorem pullbackTensorIso_inv_snd :
    (pullbackTensorIso K).inv ≫ pullback.snd (smoothingMorphism K) (originMorphism K) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : K →ₐ[K[X]] ZeroBaseChange K).toRingHom) :=
  AlgebraicGeometry.pullbackSpecIso_inv_snd K[X] K[X][Y] K

theorem schemeZeroFiberNodeIso_inv_fst :
    (schemeZeroFiberNodeIso K).inv ≫ pullback.fst (smoothingMorphism K) (originMorphism K) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nodeIdeal K))) := by
  rw [schemeZeroFiberNodeIso, Iso.trans_inv, Category.assoc, pullbackTensorIso_inv_fst]
  change Spec.map (CommRingCat.ofHom (baseChangeEquiv K).toRingHom) ≫ _ = _
  dsimp only [totalScheme]
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (baseChangeEquiv_comp_left K)

theorem schemeZeroFiberNodeIso_inv_snd :
    (schemeZeroFiberNodeIso K).inv ≫ pullback.snd (smoothingMorphism K) (originMorphism K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (CoordinateRing K))) := by
  rw [schemeZeroFiberNodeIso, Iso.trans_inv, Category.assoc, pullbackTensorIso_inv_snd]
  change Spec.map (CommRingCat.ofHom (baseChangeEquiv K).toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (baseChangeEquiv_comp_right K)

def complexSchemeZeroFiberNodeIso :
    SchemeZeroFiber ℂ ≅ Spec (CommRingCat.of ComplexNodeRing) := schemeZeroFiberNodeIso ℂ

end WP.Geometry.NodeBaseChange
