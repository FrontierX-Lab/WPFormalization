import Papers.WP.Proof.AlgebraicGeometry.AffineLineCoactionEffectiveDescent
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.Flat.Equalizer

/-! The actual module recovered from a faithfully flat affine coalgebra
is the ordinary module of invariant sections of that coalgebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits TensorProduct
open CategoryTheory.Comonad.ComonadicityInternal
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

private abbrev extension := ModuleCat.extendScalars (algebraMap A B)
private abbrev restriction := ModuleCat.restrictScalars (algebraMap A B)

local instance : ComonadicLeftAdjoint (extension (A := A) (B := B)) :=
  comonadicExtendScalars (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

variable (D : AffineModuleCoactionDatum A B)

private abbrev s := comonadicAdjunction (extension (A := A) (B := B))

/-- The two actual maps of affine coalgebra descent define this obstruction
to a cover section descending. -/
def affineCoactionInvariantDifference :
    (restriction (A := A) (B := B)).obj D.A ⟶
      (restriction (A := A) (B := B)).obj ((extension (A := A) (B := B)).obj
        ((restriction (A := A) (B := B)).obj D.A)) := by
  let G := restriction (A := A) (B := B)
  let F := extension (A := A) (B := B)
  let f : G.obj D.A ⟶ G.obj (F.obj (G.obj D.A)) := G.map D.a
  let g : G.obj D.A ⟶ G.obj (F.obj (G.obj D.A)) :=
    (s (A := A) (B := B)).unit.app (G.obj D.A)
  exact f - g

/-- The actual recovered module is the kernel of the two coaction maps,
with the original affine coefficient action. -/
def recoveredAffineModule_invariantKernel :
    recoveredAffineModule D ≃ₗ[A] LinearMap.ker (affineCoactionInvariantDifference D).hom := by
  let adj := s (A := A) (B := B)
  let F := Comonad.comparison adj
  let f := (restriction (A := A) (B := B)).map D.a
  let g := adj.unit.app ((restriction (A := A) (B := B)).obj D.A)
  let e : recoveredAffineModule D ≅ equalizer f g :=
    (Adjunction.rightAdjointUniq F.asEquivalence.toAdjunction (comparisonAdjunction adj)).app D
  let k := Preadditive.isLimitKernelForkOfFork (equalizerIsEqualizer f g)
  let q : equalizer f g ≅ ModuleCat.of A (LinearMap.ker (affineCoactionInvariantDifference D).hom) :=
    k.conePointUniqueUpToIso (ModuleCat.kernelIsLimit (affineCoactionInvariantDifference D))
  exact (e ≪≫ q).toLinearEquiv

/-- A flat affine base change preserves the actual two-map invariant kernel. -/
def recoveredAffineModule_invariantKernel_flatChange
    (T : Type) [CommRing T] [Algebra A T] [Module.Flat A T] :
    T ⊗[A] recoveredAffineModule D ≃ₗ[T]
      LinearMap.ker (AlgebraTensorModule.lTensor T T (affineCoactionInvariantDifference D).hom) :=
  AlgebraTensorModule.congr (LinearEquiv.refl T T) (recoveredAffineModule_invariantKernel D) ≪≫ₗ
    LinearMap.tensorKerEquiv T T (affineCoactionInvariantDifference D).hom

end WP.AlgebraicGeometry
