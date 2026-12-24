import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineGenerator

/-! On an affine augmentation the geometric section is the actual class modulo the ideal square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {R A : Type} [CommRing R] [CommRing A]

theorem affine_unit_value (f : CommRingCat.of A ⟶ CommRingCat.of R)
    (I : ModuleCat A) (N : (aff R).Modules)
    (c : (Scheme.Modules.pullback (Spec.map f)).obj (tilde I) ⟶ N) (x : I) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv _ _ c).app ⊤
      ((tilde.adjunction (R := CommRingCat.of A)).unit.app I x) =
      let _ := f.hom.toAlgebra
      ((tilde.adjunction (R := CommRingCat.of R)).homEquiv _ _
        ((affineAssociatedModuleBaseChangeIso f).inv.app I ≫ c)) ((1 : R) ⊗ₜ[A] x) := by
  exact ConcreteCategory.congr_hom (affineAssociatedModuleBaseChange_homEquiv f I N c) x

private theorem inv_after {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) (x : Γ(M, ⊤)) :
    e.inv.app ⊤ (e.hom.app ⊤ x) = x := by
  change (e.hom ≫ e.inv).app ⊤ x = x
  rw [e.hom_inv_id]
  rfl

variable [Algebra R A] (ε : A →ₐ[R] R)

set_option maxHeartbeats 1100000 in
-- Compare global sections through both adjunctions defining the affine pullback.
theorem conormal_value (x : RingHom.ker ε.toRingHom) :
    (sectionImage (sectionMap ε) (generator ε x) ≫
      (affineSectionConormalAssociatedIso ε).hom).app ⊤ (1 : Γ(aff R, ⊤)) =
    (tilde.adjunction (R := CommRingCat.of R)).unit.app
      (ModuleCat.of R (RingHom.ker ε.toRingHom).Cotangent)
      ((RingHom.ker ε.toRingHom).toCotangent x) := by
  let f := CommRingCat.ofHom ε.toRingHom
  let σ := Spec.map f
  let I := RingHom.ker ε.toRingHom
  let J := ModuleCat.of A I
  let K := ModuleCat.of R I.Cotangent
  let _ : Algebra A R := ε.toRingHom.toAlgebra
  have : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r => by
    change r = ε (algebraMap R A r)
    exact (ε.commutes r).symm
  have hε : Function.Surjective (algebraMap A R) :=
    fun r => ⟨algebraMap R A r, ε.commutes r⟩
  let e : (ModuleCat.extendScalars f.hom).obj J ≅ K :=
    ((affineSectionTensorConormal hε).restrictScalars R).toModuleIso
  let c : (Scheme.Modules.pullback σ).obj (tilde J) ⟶ tilde K :=
    (affineAssociatedModuleBaseChangeIso f).hom.app J ≫ (tilde.functor _).map e.hom
  let E := affineSectionIdealAssociatedIso ε
  have he : (affineSectionConormalAssociatedIso ε).hom =
      (Scheme.Modules.pullback σ).map E.inv ≫ c := rfl
  rw [he, ← Category.assoc, sectionImage_post]
  have hg : (generator ε x ≫ E.inv).app ⊤ (1 : Γ(aff A, ⊤)) =
      (tilde.adjunction (R := CommRingCat.of A)).unit.app J x := by
    change E.inv.app ⊤ ((generator ε x).app ⊤ (1 : Γ(aff A, ⊤))) = _
    rw [generator_value]
    exact inv_after E _
  rw [sectionImage, Category.assoc, actualPulledSectionValue, hg,
    affine_unit_value f J (tilde K) c x]
  have hc : (affineAssociatedModuleBaseChangeIso f).inv.app J ≫ c =
      (tilde.functor _).map e.hom := by
    unfold c
    rw [Iso.inv_hom_id_app_assoc]
  rw [hc, Adjunction.homEquiv_unit]
  have hn := ConcreteCategory.congr_hom
    ((tilde.adjunction (R := CommRingCat.of R)).unit.naturality e.hom)
    ((1 : R) ⊗ₜ[A] x)
  refine hn.symm.trans ?_
  change (tilde.adjunction (R := CommRingCat.of R)).unit.app K
    (affineSectionTensorConormal hε ((1 : R) ⊗ₜ[A] x)) = _
  rw [affineSectionTensorConormal_one_tmul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
