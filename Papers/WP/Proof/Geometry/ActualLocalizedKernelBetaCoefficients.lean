import Papers.WP.Proof.Geometry.ActualLocalizedConormalCoefficients
import Mathlib.Algebra.GroupWithZero.Regular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.Geometry.SectionConormal.Scalars
open WP.Geometry.SectionConormal
variable (X : Scheme.{0}) (a : Γ(X, ⊤))

def coefficientSections : (unit X).sections :=
  (unit X).val.sectionsMk
    (fun U => X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op a) (by
      intro U V f
      change X.presheaf.map f (X.presheaf.map (homOfLE le_top).op a) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl)

/-- Actual multiplication on the structure module, retaining every open. -/
def multiply : unit X ⟶ unit X := (unit X).unitHomEquiv.symm (coefficientSections X a)

theorem multiply_value (U : X.Opens) (r : Γ(X, U)) :
    (multiply X a).app U r = r * X.presheaf.map (homOfLE le_top).op a := rfl

@[reassoc] theorem multiply_comp (b : Γ(X, ⊤)) :
    multiply X a ≫ multiply X b = multiply X (a * b) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  change Γ(X, U) at r
  change (r * X.presheaf.map (homOfLE le_top).op a) *
    X.presheaf.map (homOfLE le_top).op b = r * X.presheaf.map (homOfLE le_top).op (a * b)
  rw [map_mul, mul_assoc]

@[simp] theorem multiply_one : multiply X 1 = 𝟙 (unit X) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  change Γ(X, U) at r
  change r * X.presheaf.map (homOfLE le_top).op 1 = r
  rw [map_one, mul_one]

def multiplyIso (u : Γ(X, ⊤)ˣ) : unit X ≅ unit X where
  hom := multiply X (u : Γ(X, ⊤))
  inv := multiply X (u⁻¹ : Γ(X, ⊤)ˣ)
  hom_inv_id := by rw [multiply_comp, Units.mul_inv, multiply_one]
  inv_hom_id := by rw [multiply_comp, Units.inv_mul, multiply_one]

theorem multiply_isIso (ha : IsUnit a) : IsIso (multiply X a) := by
  have he : multiply X a = (multiplyIso X ha.unit).hom := by
    change multiply X a = multiply X (ha.unit : Γ(X, ⊤))
    exact congrArg (multiply X) ha.unit_spec.symm
  rw [he]
  infer_instance

@[reassoc] theorem multiply_unitToPush {Y : Scheme.{0}} (f : X ⟶ Y) (a : Γ(Y, ⊤)) :
    multiply Y a ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward f).map (multiply X (f.appTop a)) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  change Γ(Y, U) at r
  change f.app U (r * Y.presheaf.map (homOfLE le_top).op a) =
    f.app U r * X.presheaf.map (homOfLE le_top).op (f.appTop a)
  rw [map_mul, PolynomialKernel.section_restrict_appTop]

/-- Stock pullback of actual scalar multiplication, as an entire sheaf-module arrow. -/
@[reassoc] theorem multiply_pullback {Y : Scheme.{0}} (f : X ⟶ Y) (a : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (multiply Y a) ≫ (GlobalConormal.unitPullbackIso f).hom =
      (GlobalConormal.unitPullbackIso f).hom ≫ multiply X (f.appTop a) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  change multiply Y a ≫
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) ≫ _
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (unit Y) (unit X)
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [hu]
  exact multiply_unitToPush X f a

end WP.Geometry.SectionConormal.Scalars

namespace WP.Geometry.IntrinsicConormalMatching
open ActualMarkedCoordinates SmoothParameterChanges SectionConormal
open SectionConormal.Comparison SectionConormal.BaseChangeGlobalPrincipal
variable (K : Type) [Field K]

abbrev LocalCurve (j : Fin 4) := Spec (CommRingCat.of (Localized K j))
abbrev CommonBase := Spec (CommRingCat.of (B K))

def sourceMark (j : Fin 4) : CommonBase K ⟶ LocalCurve K j :=
  Spec.map (CommRingCat.ofHom (sectionRing K j))

instance sourceMark_closed (j : Fin 4) : IsClosedImmersion (sourceMark K j) :=
  IsClosedImmersion.spec_of_surjective _ (fun b => ⟨coefficient K j b,
    sectionRing_coefficient K j b⟩)

def sourceQ (j : Fin 4) : Γ(LocalCurve K j, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).inv (sourceEquation K j)

theorem sourceQ_principal (j : Fin 4) :
    (sourceMark K j).ker.ideal ⟨⊤, isAffineOpen_top (LocalCurve K j)⟩ =
      Ideal.span {sourceQ K j} := by
  rw [sourceMark, WP.Geometry.OriginalMarkedCartier.specMap_kernel_top]
  change (sourceIdeal K j).comap (Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).hom.hom = _
  rw [sourceIdeal_principal]
  exact WP.Geometry.OriginalMarkedCartier.span_comap_equiv
    (Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).commRingCatIsoToRingEquiv _

theorem sourceQ_regular (j : Fin 4) : IsRegular (sourceQ K j) := by
  apply WP.Geometry.OriginalMarkedCartier.regular_of_injective
    (Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).hom.hom
    (ConcreteCategory.bijective_of_isIso _).1
  change IsRegular ((Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).inv _))
  rw [Iso.inv_hom_id_apply]
  exact IsRegular.of_ne_zero (sourceEquation_ne_zero K j)

/-- Independent principal frame of the genuine SINGLE evaluation kernel sheaf on Spec L. -/
def sourceFrame (j : Fin 4) : unit (LocalCurve K j) ≅ ideal (sourceMark K j) :=
  globalPrincipalKernelIso (sourceMark K j) (sourceQ K j)
    (sourceQ_principal K j) (sourceQ_regular K j)

theorem sourceFrame_inclusion (j : Fin 4) (U : (LocalCurve K j).Opens)
    (r : Γ(LocalCurve K j, U)) :
    (inclusion (sourceMark K j)).app U ((sourceFrame K j).hom.app U r) =
      r * (LocalCurve K j).presheaf.map (homOfLE le_top).op (sourceQ K j) :=
  globalPrincipalKernelMap_inclusion (sourceMark K j) (sourceQ K j) (sourceQ_principal K j) U r

abbrev targetMark (i : Fin 3) (j : Fin 4) :=
  PolynomialKernel.mark (B K) (safeCoordinate K (labelPermutation i j))

def deltaMap (i : Fin 3) (j : Fin 4) : LocalCurve K j ⟶ PolynomialKernel.Curve (B K) :=
  Spec.map (CommRingCat.ofHom (targetRingMap K i j))

@[reassoc] theorem deltaMark_square (i : Fin 3) (j : Fin 4) :
    sourceMark K j ≫ deltaMap K i j = (𝟙 (CommonBase K)) ≫ targetMark K i j := by
  rw [Category.id_comp]
  exact single_section_whole K i j

def factorSection (i : Fin 3) (j : Fin 4) : Γ(LocalCurve K j, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).inv (factor K i j)

theorem equation_pull (i : Fin 3) (j : Fin 4) :
    (deltaMap K i j).appTop
      (PolynomialKernel.equation (B K) (safeCoordinate K (labelPermutation i j))) =
        factorSection K i j * sourceQ K j := by
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (targetRingMap K i j)))
      (targetEquation K i j)
  have h := h.symm
  change (deltaMap K i j).appTop
    (PolynomialKernel.equation (B K) (safeCoordinate K (labelPermutation i j))) =
      (Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).inv
        (targetRingMap K i j (targetEquation K i j)) at h
  rw [actual_delta_factorization, map_mul] at h
  exact h

/-- The original canonical theta, computed by its actual inclusion on every open. -/
theorem theta_frame (i : Fin 3) (j : Fin 4) :
    (PolynomialKernel.frame (B K) (safeCoordinate K (labelPermutation i j))).hom ≫
      theta (targetMark K i j) (sourceMark K j) (deltaMap K i j) (𝟙 _)
        (deltaMark_square K i j) =
    SheafOfModules.unitToPushforwardObjUnit (deltaMap K i j).toRingCatSheafHom ≫
      (Scheme.Modules.pushforward (deltaMap K i j)).map
        (Scalars.multiply (LocalCurve K j) (factorSection K i j) ≫ (sourceFrame K j).hom) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  change Γ(PolynomialKernel.Curve (B K), U) at r
  apply SectionConormal.BaseChange.inclusion_injective (sourceMark K j) (deltaMap K i j ⁻¹ᵁ U)
  have he := congrArg
    (fun m : ideal (targetMark K i j) ⟶
        (Scheme.Modules.pushforward (deltaMap K i j)).obj (unit (LocalCurve K j)) =>
      m.app U ((PolynomialKernel.frame (B K)
        (safeCoordinate K (labelPermutation i j))).hom.app U r))
    (theta_inclusion (targetMark K i j) (sourceMark K j) (deltaMap K i j) (𝟙 _)
      (deltaMark_square K i j))
  change (inclusion (sourceMark K j)).app _
    ((theta (targetMark K i j) (sourceMark K j) (deltaMap K i j) (𝟙 _)
      (deltaMark_square K i j)).app U
        ((PolynomialKernel.frame (B K) (safeCoordinate K (labelPermutation i j))).hom.app U r)) =
    (deltaMap K i j).app U ((inclusion (targetMark K i j)).app U
      ((PolynomialKernel.frame (B K) (safeCoordinate K (labelPermutation i j))).hom.app U r)) at he
  change (inclusion (sourceMark K j)).app _
    ((theta (targetMark K i j) (sourceMark K j) (deltaMap K i j) (𝟙 _)
      (deltaMark_square K i j)).app U
        ((PolynomialKernel.frame (B K) (safeCoordinate K (labelPermutation i j))).hom.app U r)) =
    (inclusion (sourceMark K j)).app _ ((sourceFrame K j).hom.app _
      ((Scalars.multiply (LocalCurve K j) (factorSection K i j)).app _ ((deltaMap K i j).app U r)))
  rw [he, PolynomialKernel.frame_inclusion, sourceFrame_inclusion, Scalars.multiply_value,
    map_mul, PolynomialKernel.section_restrict_appTop, equation_pull, map_mul, mul_assoc]

/-- Whole coefficient equality for the ORIGINAL beta; no separate replacement map. -/
theorem beta_frame (i : Fin 3) (j : Fin 4) :
    (Scheme.Modules.pullback (deltaMap K i j)).map
      (PolynomialKernel.frame (B K) (safeCoordinate K (labelPermutation i j))).hom ≫
        beta (targetMark K i j) (sourceMark K j) (deltaMap K i j) (𝟙 _)
          (deltaMark_square K i j) =
    (GlobalConormal.unitPullbackIso (deltaMap K i j)).hom ≫
      Scalars.multiply (LocalCurve K j) (factorSection K i j) ≫ (sourceFrame K j).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (deltaMap K i j)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  rw [beta, Equiv.apply_symm_apply, theta_frame]
  congr 1
  change SheafOfModules.unitToPushforwardObjUnit (deltaMap K i j).toRingCatSheafHom =
    (Scheme.Modules.pullbackPushforwardAdjunction (deltaMap K i j)).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit (deltaMap K i j).toRingCatSheafHom)
  exact (Equiv.apply_symm_apply _ _).symm

theorem factor_isUnit (i : Fin 3) (j : Fin 4) : IsUnit (factor K i j) := by
  have ht : IsUnit (coefficient K j (SmoothBaseP1.parameter K)) := by
    rw [← parameterUnitOn_coe]
    exact (parameterUnitOn K j).isUnit
  fin_cases i
  · exact isUnit_one
  · change IsUnit (reciprocalFactor K j)
    unfold reciprocalFactor
    split_ifs
    · exact ht
    · exact ((denominatorUnit K j)⁻¹).isUnit.neg
  · change IsUnit (reflectedFactor K j)
    unfold reflectedFactor
    split_ifs
    · exact ((denominatorUnit K j)⁻¹).isUnit
    · exact ht.mul ((denominatorUnit K j)⁻¹).isUnit
    · exact (ht.mul ((oneMinusUnitOn K j)⁻¹).isUnit).neg
    · exact ((denominatorUnit K j)⁻¹).isUnit.mul ((oneMinusUnitOn K j)⁻¹).isUnit

theorem factorSection_isUnit (i : Fin 3) (j : Fin 4) : IsUnit (factorSection K i j) :=
  (factor_isUnit K i j).map (Scheme.ΓSpecIso (CommRingCat.of (Localized K j))).inv.hom

theorem beta_isIso (i : Fin 3) (j : Fin 4) :
    IsIso (beta (targetMark K i j) (sourceMark K j) (deltaMap K i j) (𝟙 _)
      (deltaMark_square K i j)) := by
  have := Scalars.multiply_isIso (LocalCurve K j) (factorSection K i j)
    (factorSection_isUnit K i j)
  have h : IsIso ((Scheme.Modules.pullback (deltaMap K i j)).map
      (PolynomialKernel.frame (B K) (safeCoordinate K (labelPermutation i j))).hom ≫
        beta (targetMark K i j) (sourceMark K j) (deltaMap K i j) (𝟙 _)
          (deltaMark_square K i j)) := by
    rw [beta_frame]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.pullback (deltaMap K i j)).map
      (PolynomialKernel.frame (B K) (safeCoordinate K (labelPermutation i j))).hom) _

theorem factorSection_at_mark (i : Fin 3) (j : Fin 4) :
    (sourceMark K j).appTop (factorSection K i j) =
      (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv (computedRatio K i j) := by
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (sectionRing K j))) (factor K i j)
  have h := h.symm
  change (sourceMark K j).appTop (factorSection K i j) =
    (Scheme.ΓSpecIso (CommRingCat.of (B K))).inv (sectionRing K j (factor K i j)) at h
  rw [factor_at_section] at h
  exact h

end WP.Geometry.IntrinsicConormalMatching
