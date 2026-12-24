import Papers.WP.Proof.AlgebraicGeometry.ActualAffineScalarPullbackComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleAtlasBaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/-! The actual coordinates on the twice transported canonical chart
agree with the direct chart coordinates under the scalar pullback composition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

variable {R S T A : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The actual iterated affine scalar coordinates in the composite coordinates. -/
def scalarCoordinateComposition [Algebra R A] :
    T ⊗[S] (S ⊗[R] A) ≃ₐ[T] T ⊗[R] A :=
  Algebra.TensorProduct.cancelBaseChange R S T T A

/-- The comparison preserves every original chart coefficient. -/
theorem scalarCoordinateComposition_symm_one_tmul [Algebra R A] (a : A) :
    (scalarCoordinateComposition (R := R) (S := S) (T := T) (A := A)).symm
        ((1 : T) ⊗ₜ[R] a) = (1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a) :=
  Algebra.TensorProduct.cancelBaseChange_symm_tmul R S T T A 1 a

variable {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}

private abbrev scalarMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

private abbrev firstGround := pullback.snd p (scalarMap R S)
private abbrev firstProjection := pullback.fst p (scalarMap R S)
private abbrev secondProjection := pullback.fst (firstGround (S := S) (p := p)) (scalarMap S T)

private abbrev firstTotal := pullback p (scalarMap R S)

variable {y : firstTotal (p := p) (S := S)}
  (F : ActualRelativeCanonicalModuleFrame p (firstProjection (p := p) (S := S) y))

private def firstFrame : ActualRelativeCanonicalModuleFrame (firstGround (p := p) (S := S)) y :=
  letI := F.ground
  F.scalarChange (F.line.affineBaseChange S) (F.line.affineBaseChangeCoefficient S)

set_option maxHeartbeats 600000 in
-- Both sides use dependent ring instances for the actual two affine charts.
/-- The composite pullback isomorphism identifies the actual iterated
chart with the direct chart by the original tensor-coordinate comparison. -/
theorem scalarChangeChart_comp :
    letI := F.ground
    let C := T ⊗[R] F.ring
    let B := T ⊗[S] (S ⊗[R] F.ring)
    let b : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of C) :=
      Spec.map ((scalarCoordinateComposition (R := R) (S := S)
        (T := T) (A := F.ring)).symm.toCommRingCatIso.hom)
    (firstFrame F).scalarChangeChart (S := T) ≫
        (actualAffineScalarPullbackCompIso (S := S) (T := T) p).hom =
      b ≫ F.scalarChangeChart (S := T) := by
  let := F.ground
  intro C B b
  let A := F.ring
  let A₁ := S ⊗[R] A
  let j := F.toOriginal
  let j₁ := F.scalarChangeChart (S := S)
  let j₂ := (firstFrame F).scalarChangeChart (S := T)
  let j₀ := F.scalarChangeChart (S := T)
  let a₁ := Spec.map (CommRingCat.ofHom (algebraMap A A₁))
  let a₂ := Spec.map (CommRingCat.ofHom (algebraMap A₁ B))
  let a₀ := Spec.map (CommRingCat.ofHom (algebraMap A C))
  have h₁ : a₁ ≫ j = j₁ ≫ firstProjection (p := p) (S := S) :=
    (F.scalarChangeChart_isPullback (S := S)).w
  have h₂ : a₂ ≫ j₁ = j₂ ≫ secondProjection (p := p) (S := S) (T := T) :=
    ((firstFrame F).scalarChangeChart_isPullback (S := T)).w
  have h₀ : a₀ ≫ j = j₀ ≫ pullback.fst p (scalarMap R T) :=
    (F.scalarChangeChart_isPullback (S := T)).w
  have hMap : a₂ ≫ a₁ = b ≫ a₀ := by
    change Spec.map (CommRingCat.ofHom (algebraMap A₁ B)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A A₁)) =
      Spec.map ((scalarCoordinateComposition (R := R) (S := S)
        (T := T) (A := A)).symm.toCommRingCatIso.hom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A C))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  apply pullback.hom_ext
  · change (j₂ ≫ (actualAffineScalarPullbackCompIso (S := S) (T := T) p).hom) ≫
        pullback.fst p (scalarMap R T) = (b ≫ j₀) ≫ pullback.fst p (scalarMap R T)
    rw [Category.assoc, actualAffineScalarPullbackCompIso_fst, Category.assoc, ← h₀]
    change j₂ ≫ secondProjection (p := p) (S := S) (T := T) ≫
      firstProjection (p := p) (S := S) = b ≫ a₀ ≫ j
    rw [← Category.assoc j₂, ← h₂, Category.assoc a₂, ← h₁,
      ← Category.assoc a₂, hMap, Category.assoc]
  · change (j₂ ≫ (actualAffineScalarPullbackCompIso (S := S) (T := T) p).hom) ≫
        pullback.snd p (scalarMap R T) = (b ≫ j₀) ≫ pullback.snd p (scalarMap R T)
    rw [Category.assoc, actualAffineScalarPullbackCompIso_snd, Category.assoc]
    rw [show j₂ ≫ pullback.snd (firstGround (p := p) (S := S)) (scalarMap S T) =
        Spec.map (CommRingCat.ofHom (algebraMap T B)) from
      (firstFrame F).scalarChangeChart_projection_eq (S := T),
      show j₀ ≫ pullback.snd p (scalarMap R T) =
        Spec.map (CommRingCat.ofHom (algebraMap T C)) from
      F.scalarChangeChart_projection_eq (S := T)]
    change Spec.map (CommRingCat.ofHom (algebraMap T B)) =
      Spec.map ((scalarCoordinateComposition (R := R) (S := S)
        (T := T) (A := A)).symm.toCommRingCatIso.hom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap T C))
    rw [← Spec.map_comp]
    congr 1

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
