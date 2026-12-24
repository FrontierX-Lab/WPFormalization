import Papers.WP.Proof.AlgebraicGeometry.AffineMarkedIdealInclusion
import Papers.WP.Proof.AlgebraicGeometry.AffineAugmentationIdealBaseChange
import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChangeSections
import Papers.WP.Proof.Geometry.ActualGlobalConormalBaseChangeIso

/-! The original ideal and conormal comparisons on an arbitrary Cartesian affine section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory TensorProduct
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
attribute [local instance] Algebra.TensorProduct.rightAlgebra
open scoped ModuleCat.Algebra

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  [Algebra R A] [Algebra R T] (ε : A →ₐ[R] R)

private abbrev changedSectionRingMap :
    CommRingCat.of A ⟶ CommRingCat.of (T ⊗[R] A) :=
  CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] T ⊗[R] A).toRingHom

private abbrev sectionSpec (ε : A →ₐ[R] R) :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom ε.toRingHom)

/-- The actual affine section and its tensor-product base change have the
canonical commuting square over the indicated base map. -/
theorem affineSection_tensorSquare_comm :
    sectionSpec (baseChangedAugmentation (T := T) ε) ≫ Spec.map (changedSectionRingMap (T := T)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ sectionSpec ε := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change baseChangedAugmentation ε ((1 : T) ⊗ₜ[R] r) = algebraMap R T (ε r)
  simp [Algebra.smul_def]

private def affineIdealExtension :
    (ModuleCat.extendScalars (changedSectionRingMap (R := R) (A := A) (T := T)).hom).obj
      (ModuleCat.of A (RingHom.ker ε.toRingHom)) ≅
        ModuleCat.of (T ⊗[R] A) (RingHom.ker (baseChangedAugmentation (T := T) ε).toRingHom) :=
  (affineAugmentationIdealBaseChange (T := T) ε).toModuleIso

private theorem affineIdealExtension_one_tmul (a : RingHom.ker ε.toRingHom) :
    ((affineIdealExtension (T := T) ε).hom
      ((1 : T ⊗[R] A) ⊗ₜ[A] a)).val =
        (1 : T) ⊗ₜ[R] a.val := by
  change (affineAugmentationIdealBaseChange (T := T) ε ((1 : T ⊗[R] A) ⊗ₜ[A] a)).val =
    (1 : T) ⊗ₜ[R] a.val
  rw [Algebra.TensorProduct.one_def, affineAugmentationIdealBaseChange_tmul, one_mul]

/-- The existing adjoint ideal comparison for the original affine section
is invertible on its literal arbitrary tensor-product base change. -/
theorem affineSection_tensorBeta_isIso :
    IsIso (beta (sectionSpec ε) (sectionSpec (baseChangedAugmentation (T := T) ε))
      (Spec.map (changedSectionRingMap (T := T))) (Spec.map (CommRingCat.ofHom (algebraMap R T)))
      (affineSection_tensorSquare_comm (T := T) ε)) := by
  let A₀ := CommRingCat.of A
  let B₀ := CommRingCat.of (T ⊗[R] A)
  let f := changedSectionRingMap (R := R) (A := A) (T := T)
  let l := Spec.map f
  let v := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let η := baseChangedAugmentation (T := T) ε
  let σ := sectionSpec ε
  let τ := sectionSpec η
  let h := affineSection_tensorSquare_comm (T := T) ε
  let b := beta σ τ l v h
  let I := ModuleCat.of A (RingHom.ker ε.toRingHom)
  let J := ModuleCat.of (T ⊗[R] A) (RingHom.ker η.toRingHom)
  let F := Scheme.Modules.pullback l
  let Γ₁ := moduleSpecΓFunctor (R := A₀)
  let Γ₂ := moduleSpecΓFunctor (R := B₀)
  let S := ModuleCat.restrictScalars f.hom
  let adj := (ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := B₀))
  let eI := affineSectionIdealAssociatedIso ε
  let eJ := affineSectionIdealAssociatedIso η
  let eF := affineAssociatedModuleBaseChangeIso f
  let eE := affineIdealExtension (T := T) ε
  let m : (tilde.functor A₀ ⋙ Scheme.Modules.pullback (Spec.map f)).obj I ⟶ ideal τ :=
    F.map eI.hom ≫ b
  let m' : (ModuleCat.extendScalars f.hom ⋙ tilde.functor B₀).obj I ⟶ ideal τ :=
    (tilde.functor B₀).map eE.hom ≫ eJ.hom
  have he : eF.inv.app I ≫ m = m' := by
    apply (adj.homEquiv _ _).injective
    rw [← affineAssociatedModuleBaseChange_homEquiv f I (ideal τ) m]
    have hmono : Mono (S.map (Γ₂.map (inclusion τ))) :=
      (ModuleCat.mono_iff_injective _).mpr
        (WP.Geometry.SectionConormal.BaseChange.inclusion_injective τ ⊤)
    apply (cancel_mono (S.map (Γ₂.map (inclusion τ)))).mp
    have hn : (affinePushforwardGlobalSectionsIso f).hom.app (ideal τ) ≫ S.map (Γ₂.map (inclusion τ)) =
        (Scheme.Modules.pushforward l ⋙ Γ₁).map (inclusion τ) ≫
          (affinePushforwardGlobalSectionsIso f).hom.app (unit (Spec B₀)) :=
      ((affinePushforwardGlobalSectionsIso f).hom.naturality (inclusion τ)).symm
    rw [Category.assoc, hn, ← Category.assoc]
    let pb := Scheme.Modules.pullbackPushforwardAdjunction l
    let tl := tilde.adjunction (R := A₀)
    let old := tl.comp pb
    have hright : old.homEquiv I _ (m ≫ inclusion τ) =
        old.homEquiv I _ m ≫ (Scheme.Modules.pushforward l ⋙ Γ₁).map (inclusion τ) :=
      old.homEquiv_naturality_right m (inclusion τ)
    change (old.homEquiv I _ m ≫ (Scheme.Modules.pushforward l ⋙ Γ₁).map (inclusion τ)) ≫
        (affinePushforwardGlobalSectionsIso f).hom.app (unit (Spec B₀)) =
      adj.homEquiv _ _ m' ≫ S.map (Γ₂.map (inclusion τ))
    rw [← hright]
    have hcoef : old.homEquiv I _ (m ≫ inclusion τ) =
        tl.homEquiv I _ (eI.hom ≫ zeta σ l) := by
      change tl.homEquiv I _ (pb.homEquiv _ _ (m ≫ inclusion τ)) =
        tl.homEquiv I _ (eI.hom ≫ zeta σ l)
      congr 1
      rw [show m = F.map eI.hom ≫ b from rfl, Category.assoc,
        pb.homEquiv_naturality_left, pb.homEquiv_naturality_right]
      rw [show pb.homEquiv _ _ b = theta σ τ l v h from Equiv.apply_symm_apply _ _]
      rw [theta_inclusion]
    rw [hcoef]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (affinePushforwardGlobalSectionsIso f).hom.app (unit (Spec B₀))
      (((eI.hom ≫ zeta σ l).app ⊤) ((tilde.adjunction (R := A₀)).unit.app I a)) = _
    rw [affinePushforwardGlobalSectionsIso_apply]
    change l.appTop ((inclusion σ).app ⊤ (eI.hom.app ⊤
      ((tilde.adjunction (R := A₀)).unit.app I a))) = _
    rw [affineSectionIdealAssociatedIso_generator_inclusion]
    have ha := (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) a.val).symm
    change l.appTop ((Scheme.ΓSpecIso A₀).inv a.val) = (Scheme.ΓSpecIso B₀).inv (f a.val) at ha
    rw [ha]
    symm
    change (Γ₂.map (inclusion τ)) (adj.homEquiv _ _ m' a) = _
    let tb := tilde.adjunction (R := B₀)
    let e0 : J ⟶ Γ₂.obj (tilde J) := tb.unit.app J
    have hm' : tb.homEquiv _ _ m' = eE.hom ≫ e0 ≫ Γ₂.map eJ.hom := by
      exact (tb.homEquiv_naturality_left eE.hom eJ.hom).trans
        (congrArg (eE.hom ≫ ·) (tb.homEquiv_unit _ _ eJ.hom))
    change (Γ₂.map (inclusion τ)) ((tb.homEquiv _ _ m') ((1 : T ⊗[R] A) ⊗ₜ[A] a)) = _
    rw [hm']
    change (inclusion τ).app ⊤ (eJ.hom.app ⊤ (e0 (eE.hom ((1 : T ⊗[R] A) ⊗ₜ[A] a)))) = _
    exact (affineSectionIdealAssociatedIso_generator_inclusion η
      (eE.hom ((1 : T ⊗[R] A) ⊗ₜ[A] a))).trans
      (congrArg (fun z : T ⊗[R] A => (Scheme.ΓSpecIso B₀).inv z)
        (affineIdealExtension_one_tmul (T := T) ε a))
  have hm : IsIso (eF.inv.app I ≫ m) := he.symm ▸ (inferInstanceAs (IsIso m'))
  have hm' : IsIso m := IsIso.of_isIso_comp_left (eF.inv.app I) _
  exact IsIso.of_isIso_comp_left (F.map eI.hom) b

/-- The already defined conormal comparison is an isomorphism for the
original affine section on every affine base, including nonflat ones. -/
theorem affineSection_tensorConormalMap_isIso :
    IsIso (conormalMap (sectionSpec ε) (sectionSpec (baseChangedAugmentation (T := T) ε))
      (Spec.map (changedSectionRingMap (T := T))) (Spec.map (CommRingCat.ofHom (algebraMap R T)))
      (affineSection_tensorSquare_comm (T := T) ε)) := by
  have h := affineSection_tensorBeta_isIso (T := T) ε
  unfold conormalMap
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
