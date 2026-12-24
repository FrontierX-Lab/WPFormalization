import Papers.WP.Proof.Geometry.Node.NodeSmoothingFlat
import Papers.WP.Proof.Geometry.Node.NodeSmoothingZeroFiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The actual affine-scheme XY morphism is flat, by Mathlib's affine criterion.
This supplies a concrete local smoothing morphism, not a universal DM family.
-/
noncomputable section
namespace WP.Geometry.NodeSmoothing
open Polynomial AlgebraicGeometry CategoryTheory
open scoped Polynomial.Bivariate

variable (K : Type*) [Field K]

def totalScheme : Scheme := Spec (CommRingCat.of K[X][Y])
def parameterScheme : Scheme := Spec (CommRingCat.of K[X])

def smoothingMorphism : totalScheme K ⟶ parameterScheme K :=
  Spec.map (CommRingCat.ofHom (parameterMap K).toRingHom)

theorem smoothingMorphism_flat : AlgebraicGeometry.Flat (smoothingMorphism K) :=
  AlgebraicGeometry.Flat.SpecMap_iff.mpr (parameterMap_flat K)

def complexSmoothingMorphism : totalScheme ℂ ⟶ parameterScheme ℂ := smoothingMorphism ℂ

theorem complexSmoothingMorphism_flat : AlgebraicGeometry.Flat complexSmoothingMorphism :=
  smoothingMorphism_flat ℂ

end WP.Geometry.NodeSmoothing
