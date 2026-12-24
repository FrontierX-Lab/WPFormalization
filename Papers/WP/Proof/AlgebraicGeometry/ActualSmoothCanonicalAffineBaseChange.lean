import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTensorPullbackComposition

/-! Arbitrary scalar base change of the smooth branch of the original
affine canonical line, with its original relative differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra S B] [Algebra A B] [Algebra R B]
  [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R S A B]

/-- The base-changed affine smooth chart has the same relative dimension. -/
theorem smoothBaseChange_relativeOne
    (h : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap S B))) :=
  MorphismProperty.of_isPullback
    ((isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R S A B)).flip) h

/-- Take the actual smooth presentation of the canonical module after
changing its base from the original ring to the scalar-extended ring. -/
def smoothBaseChange (h : SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    ActualRelativeAffineCanonicalLine S B :=
  .smooth (smoothBaseChange_relativeOne h)

/-- On the actual smooth chart, the canonical coefficient comparison
is base change of the original relative Kähler module. -/
def smoothBaseChangeCoefficient (h : SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    B ⊗[A] (ActualRelativeAffineCanonicalLine.smooth h).coefficientModule ≃ₗ[B]
      (smoothBaseChange (S := S) (B := B) h).coefficientModule :=
  KaehlerDifferential.tensorKaehlerEquiv R S A B

/-- The scalar-extended fundamental differential is carried to the
actual differential on the base-changed smooth chart. -/
theorem smoothBaseChangeCoefficient_fundamental (h : SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))) (b : B) (x : A) :
    smoothBaseChangeCoefficient (S := S) h
        (b ⊗ₜ[A] (ActualRelativeAffineCanonicalLine.smooth h).fundamental
          (KaehlerDifferential.D R A x)) =
      b • (smoothBaseChange (S := S) h).fundamental
        (KaehlerDifferential.D S B (algebraMap A B x)) :=
  KaehlerDifferential.tensorKaehlerEquiv_tmul_D R S A B b x

/-- The actual module-sheaf inverse image is the original smooth
canonical line on the base-changed affine scheme. -/
def smoothBaseChangeIso (h : SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (ActualRelativeAffineCanonicalLine.smooth h).sheaf ≅
      (smoothBaseChange (S := S) (B := B) h).sheaf :=
  MarkedCurves.affineTensorPullback (CommRingCat.ofHom (algebraMap A B)) rfl
      (ActualRelativeAffineCanonicalLine.smooth h).coefficientModule ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (smoothBaseChangeCoefficient (S := S) h).toModuleIso

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
