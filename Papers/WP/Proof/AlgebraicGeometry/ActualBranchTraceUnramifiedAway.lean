import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceGenericBase
import Mathlib.RingTheory.RingHom.Unramified

/-! Formal unramifiedness on the complement of the origin after restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {U S D H : Type} [CommRing U] [CommRing S] [CommRing D] [CommRing H]
    [Algebra U S] [Algebra U D] [Algebra U H] [Algebra D H] [Algebra S H]
    [IsScalarTower U D H] [IsScalarTower U S H]
    (M : Submonoid U) [IsLocalization (Algebra.algebraMapSubmonoid D M) H]

include M in
theorem unramified_away (x : U)
    [Algebra.FormallyUnramified (Localization.Away x) (Localization.Away x ⊗[U] D)] :
    Algebra.FormallyUnramified (Localization.Away (algebraMap U S x))
      (Localization.Away (algebraMap U S x) ⊗[S] H) := by
  let y := algebraMap U S x
  let P := Localization.Away x
  let Q := Localization.Away y
  let E := P ⊗[U] D
  let F := Q ⊗[S] H
  let b := (algebraMap H F).comp (algebraMap D H)
  have he : b.comp (algebraMap U D) =
      ((algebraMap Q F).comp (algebraMap S Q)).comp (algebraMap U S) := by
    unfold b
    rw [RingHom.comp_assoc,← IsScalarTower.algebraMap_eq U D H,
      IsScalarTower.algebraMap_eq U S H,← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq S H F,← IsScalarTower.algebraMap_eq S Q F]
  have hq : IsUnit (algebraMap S Q y) := IsLocalization.Away.algebraMap_isUnit _
  let i : P →+* Q := IsLocalization.Away.lift x
    (g := (algebraMap S Q).comp (algebraMap U S)) hq
  have hu : IsUnit (b (algebraMap U D x)) :=
    (DFunLike.congr_fun he x).symm ▸ (hq.map (algebraMap Q F))
  let _ : IsLocalization.Away (algebraMap U D x) E := inferInstance
  let j : E →+* F := IsLocalization.Away.lift _ hu
  have hj : j.comp (algebraMap D E) = b :=
    RingHom.ext fun a => IsLocalization.Away.lift_eq (S := E) _ hu a
  have hi : (algebraMap Q F).comp i = j.comp (algebraMap P E) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    have hi' : i.comp (algebraMap U P) = (algebraMap S Q).comp (algebraMap U S) :=
      RingHom.ext fun a => IsLocalization.Away.lift_eq (S := P) x hq a
    rw [RingHom.comp_assoc,hi',RingHom.comp_assoc (algebraMap U P),
      ← IsScalarTower.algebraMap_eq U P E,
      IsScalarTower.algebraMap_eq U D E,
      ← RingHom.comp_assoc (algebraMap U D),hj,he,RingHom.comp_assoc]
  have hr : (algebraMap D H).FormallyUnramified :=
    RingHom.formallyUnramified_algebraMap.mpr
      (Algebra.FormallyUnramified.of_isLocalization (Algebra.algebraMapSubmonoid D M))
  have ht : (algebraMap H F).FormallyUnramified :=
    RingHom.formallyUnramified_algebraMap.mpr
      (Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (algebraMap S H y)))
  rw [← RingHom.formallyUnramified_algebraMap]
  apply RingHom.FormallyUnramified.of_comp (f := i)
  rw [hi]
  exact (RingHom.formallyUnramified_algebraMap.mpr inferInstance).comp
    (.of_comp (f := algebraMap D E) (hj.symm ▸ hr.comp ht))

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
