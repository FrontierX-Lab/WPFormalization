import Papers.WP.Proof.AlgebraicGeometry.AffineSchemeModuleKernel
import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChange
import Papers.WP.Proof.AlgebraicGeometry.AffineSectionConormalBaseChange
import Papers.WP.Proof.AlgebraicGeometry.AffineSectionCotangentDifferentials
import Papers.WP.Proof.AlgebraicGeometry.AffineSectionCotangentTensor

/-! The intrinsic affine marked conormal is the associated actual cotangent module. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TensorProduct
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (ε : S →ₐ[R] R)

/-- The actual marked conormal sheaf is the associated module of the
intrinsic conormal of the independently defined augmentation ideal. -/
def affineSectionConormalAssociatedIso :
    conormal (Spec.map (CommRingCat.ofHom ε.toRingHom)) ≅
      tilde (ModuleCat.of R (RingHom.ker ε.toRingHom).Cotangent) := by
  let f := CommRingCat.ofHom ε.toRingHom
  let σ := Spec.map f
  let I := RingHom.ker ε.toRingHom
  let J := ModuleCat.of S I
  letI : Algebra S R := ε.toRingHom.toAlgebra
  letI : IsScalarTower R S R := IsScalarTower.of_algebraMap_eq fun r => by
    change r = ε (algebraMap R S r)
    exact (ε.commutes r).symm
  have hε : Function.Surjective (algebraMap S R) :=
    fun r => ⟨algebraMap R S r, ε.commutes r⟩
  let e : (ModuleCat.extendScalars f.hom).obj J ≅ ModuleCat.of R I.Cotangent :=
    ((affineSectionTensorConormal hε).restrictScalars R).toModuleIso
  exact ((Scheme.Modules.pullback σ).mapIso (affineSectionIdealAssociatedIso ε)).symm ≪≫
    (affineAssociatedModuleBaseChangeIso f).app J ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso e

/-- The actual cotangent sheaf of a marked section in a standard smooth
relative curve chart is a trivial line on that affine base. -/
theorem affineSectionConormal_trivialization [Nontrivial S]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 R S] :
    Nonempty (conormal (Spec.map (CommRingCat.ofHom ε.toRingHom)) ≅
      unit (Spec (CommRingCat.of R))) := by
  obtain ⟨b⟩ := affineSectionCotangent_rankOne ε
  let e := b.equiv (Module.Basis.singleton Unit R) (Equiv.refl Unit)
  exact ⟨affineSectionConormalAssociatedIso ε ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso e.toModuleIso ≪≫ tildeSelf⟩

variable {T : Type} [CommRing T] [Algebra R T]

/-- Pulling back the actual conormal sheaf to an arbitrary affine base
identifies it with the conormal of the section on the tensor-product chart. -/
def affineSectionConormalBaseChangeIso :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R T)))).obj
      (conormal (Spec.map (CommRingCat.ofHom ε.toRingHom))) ≅
    conormal (Spec.map (CommRingCat.ofHom (baseChangedAugmentation (T := T) ε).toRingHom)) := by
  let f := CommRingCat.ofHom (algebraMap R T)
  let K := ModuleCat.of R (RingHom.ker ε.toRingHom).Cotangent
  let τ := baseChangedAugmentation (T := T) ε
  let K' := ModuleCat.of T (RingHom.ker τ.toRingHom).Cotangent
  let E (a : Algebra R T) : ModuleCat T :=
    letI := a
    ModuleCat.of T (T ⊗[R] (RingHom.ker ε.toRingHom).Cotangent)
  have hA : (algebraMap R T).toAlgebra = ‹Algebra R T› := toAlgebra_algebraMap
  let e₀ : (ModuleCat.extendScalars f.hom).obj K ≅ E ‹Algebra R T› :=
    eqToIso (congrArg E hA)
  let e : (ModuleCat.extendScalars f.hom).obj K ≅ K' :=
    e₀ ≪≫ (actualAugmentedCotangentBaseChange (T := T) ε).toModuleIso
  exact (Scheme.Modules.pullback (Spec.map f)).mapIso (affineSectionConormalAssociatedIso ε) ≪≫
    (affineAssociatedModuleBaseChangeIso f).app K ≪≫
    (tilde.functor (CommRingCat.of T)).mapIso e ≪≫ (affineSectionConormalAssociatedIso τ).symm

end WP.AlgebraicGeometry.MarkedCurves
