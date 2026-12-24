import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Nilpotent.Lemmas

/-! An actual reduced closed subscheme is determined by its closed image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual subscheme given by a closed subset's vanishing ideal is reduced. -/
theorem vanishingIdeal_subscheme_isReduced {X : Scheme.{0}} (Z : TopologicalSpace.Closeds X) :
    IsReduced (vanishingIdeal Z).subscheme := by
  let I := vanishingIdeal Z
  apply +allowSynthFailures @AlgebraicGeometry.IsReduced.of_openCover I.subscheme
    I.subschemeCover.openCover
  intro U
  change X.affineOpens at U
  have h : (I.ideal U).IsRadical := PrimeSpectrum.isRadical_vanishingIdeal _
  let : _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) :=
    (RingHom.ker_isRadical_iff_reduced_of_surjective
      (f := Ideal.Quotient.mk (I.ideal U)) Ideal.Quotient.mk_surjective).mp (by
        rwa [Ideal.mk_ker])
  change IsReduced (Spec (CommRingCat.of (Γ(X, U) ⧸ I.ideal U)))
  infer_instance

private theorem reducedClosedImmersion_ker_eq_radical {X Y : Scheme.{0}} [IsReduced X]
    (i : X ⟶ Y) [IsClosedImmersion i] : i.ker.radical = i.ker := by
  ext U : 2
  rw [radical_ideal, i.ker_apply U]
  exact Ideal.radical_eq_iff.mpr
    ((RingHom.ker_isRadical_iff_reduced_of_surjective (i.app_surjective U U.property)).mpr
      inferInstance)

/-- Two reduced closed parts of the same scheme with equal ranges are
isomorphic over that same ambient scheme. -/
theorem reducedClosedImmersion_exists_iso_of_range_eq {X Y Z : Scheme.{0}} [IsReduced X]
    [IsReduced Y] (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : Set.range i = Set.range j) : ∃ a : X ≅ Y, a.hom ≫ j = i := by
  have hSupp : i.ker.support = j.ker.support := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker, h]
  have hRad := congrArg vanishingIdeal hSupp
  rw [vanishingIdeal_support, vanishingIdeal_support, reducedClosedImmersion_ker_eq_radical,
    reducedClosedImmersion_ker_eq_radical] at hRad
  let a := IsClosedImmersion.lift j i hRad.ge
  let : IsIso a := IsClosedImmersion.isIso_lift j i hRad.symm
  exact ⟨asIso a, IsClosedImmersion.lift_fac _ _ _⟩

/-- A reduced closed source factors through another actual closed
immersion when its underlying range is contained in that closed part. -/
theorem reducedClosedImmersion_exists_lift_of_range_subset {X Y Z : Scheme.{0}} [IsReduced X]
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : Set.range i ⊆ Set.range j) : ∃ a : X ⟶ Y, a ≫ j = i := by
  have hSupp : i.ker.support ≤ j.ker.support := by
    change (i.ker.support : Set Z) ⊆ (j.ker.support : Set Z)
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker]
    exact closure_mono h
  have hKer : j.ker ≤ i.ker := calc
    j.ker ≤ j.ker.radical := le_radical _
    _ = vanishingIdeal j.ker.support := vanishingIdeal_support.symm
    _ ≤ vanishingIdeal i.ker.support := vanishingIdeal_antimono hSupp
    _ = i.ker.radical := vanishingIdeal_support
    _ = i.ker := reducedClosedImmersion_ker_eq_radical i
  exact ⟨IsClosedImmersion.lift j i hKer, IsClosedImmersion.lift_fac _ _ _⟩

end WP.AlgebraicGeometry.MarkedCurves
