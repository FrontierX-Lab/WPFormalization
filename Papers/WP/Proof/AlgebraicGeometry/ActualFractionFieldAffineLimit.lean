import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! The actual fraction field of an affine domain is the colimit of its
principal affine localizations, with all transition and base maps retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A : Type) [CommRing A] [IsDomain A]

abbrev FractionLocalizationIndex := Finset {a : A // a ≠ 0}

/-- The principal localization at the product of the retained denominators. -/
def fractionLocalizationDenominator (i : FractionLocalizationIndex A) : A :=
  ∏ x ∈ i, x.1

/-- Every stage is a nonempty basic open of the original integral affine scheme. -/
theorem fractionLocalizationDenominator_ne_zero (i : FractionLocalizationIndex A) :
    fractionLocalizationDenominator A i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ x.2

abbrev FractionLocalizationStage (i : FractionLocalizationIndex A) :=
  Localization.Away (fractionLocalizationDenominator A i)

omit [IsDomain A] in
private theorem denominator_dvd {i j : FractionLocalizationIndex A} (u : i ⟶ j) :
    fractionLocalizationDenominator A i ∣ fractionLocalizationDenominator A j :=
  Finset.prod_dvd_prod_of_subset _ _ Subtype.val u.le

private def transition {i j : FractionLocalizationIndex A} (u : i ⟶ j) :
    FractionLocalizationStage A i →+* FractionLocalizationStage A j :=
  IsLocalization.Away.lift (g := algebraMap A (FractionLocalizationStage A j))
    (fractionLocalizationDenominator A i)
    (IsLocalization.Away.isUnit_of_dvd (fractionLocalizationDenominator A j) (denominator_dvd A u))

omit [IsDomain A] in
private theorem transition_base {i j : FractionLocalizationIndex A} (u : i ⟶ j) (a : A) :
    transition A u (algebraMap A (FractionLocalizationStage A i) a) =
      algebraMap A (FractionLocalizationStage A j) a := IsLocalization.Away.lift_eq _ _ _

/-- The actual principal affine localizations, ordered by adding denominators. -/
def actualFractionLocalizationRingDiagram : FractionLocalizationIndex A ⥤ CommRingCat where
  obj i := CommRingCat.of (FractionLocalizationStage A i)
  map u := CommRingCat.ofHom (transition A u)
  map_id i := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (fractionLocalizationDenominator A i))
    apply RingHom.ext
    intro a
    exact transition_base A (𝟙 i) a
  map_comp {i j k} u v := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (fractionLocalizationDenominator A i))
    apply RingHom.ext
    intro a
    change transition A (u ≫ v) (algebraMap A (FractionLocalizationStage A i) a) =
      transition A v (transition A u (algebraMap A (FractionLocalizationStage A i) a))
    rw [transition_base, transition_base, transition_base]

variable (L : Type) [Field L] [Algebra A L] [IsFractionRing A L]

private def toFraction (i : FractionLocalizationIndex A) : FractionLocalizationStage A i →+* L :=
  IsLocalization.Away.lift (fractionLocalizationDenominator A i)
    (isUnit_iff_ne_zero.mpr fun h ↦ fractionLocalizationDenominator_ne_zero A i
      ((IsFractionRing.injective A L) (by rw [h, map_zero])))

private theorem toFraction_base (i : FractionLocalizationIndex A) (a : A) :
    toFraction A L i (algebraMap A (FractionLocalizationStage A i) a) = algebraMap A L a :=
  IsLocalization.Away.lift_eq _ _ _

private theorem toFraction_injective (i : FractionLocalizationIndex A) :
    Function.Injective (toFraction A L i) := by
  apply (injective_iff_map_eq_zero (toFraction A L i)).mpr
  intro z hz
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq
    (Submonoid.powers (fractionLocalizationDenominator A i)) z
  have H := congrArg (toFraction A L i)
    (IsLocalization.mk'_spec (FractionLocalizationStage A i) a b)
  rw [map_mul, hz, zero_mul, toFraction_base] at H
  have ha : a = 0 := by
    apply IsFractionRing.injective A L
    simpa only [map_zero] using H.symm
  simp [ha]

/-- The actual fraction field with the original morphisms from the
principal affine localizations. -/
def actualFractionLocalizationRingCocone : Cocone (actualFractionLocalizationRingDiagram A) where
  pt := CommRingCat.of L
  ι := {
    app := fun i ↦ CommRingCat.ofHom (toFraction A L i)
    naturality := by
      intro i j u
      apply CommRingCat.hom_ext
      change (toFraction A L j).comp (transition A u) = toFraction A L i
      apply IsLocalization.ringHom_ext (Submonoid.powers (fractionLocalizationDenominator A i))
      apply RingHom.ext
      intro a
      change toFraction A L j (transition A u (algebraMap A (FractionLocalizationStage A i) a)) =
        toFraction A L i (algebraMap A (FractionLocalizationStage A i) a)
      rw [transition_base, toFraction_base, toFraction_base] }

/-- The actual principal localizations have the original fraction field as colimit. -/
def actualFractionLocalizationRingCocone_isColimit :
    IsColimit (actualFractionLocalizationRingCocone A L) := by
  classical
  let D := actualFractionLocalizationRingDiagram A
  let c := actualFractionLocalizationRingCocone A L
  let f := colimit.desc D c
  have H (i) (x : FractionLocalizationStage A i) :
      f ((colimit.ι D i) x) = toFraction A L i x :=
    ConcreteCategory.congr_hom (colimit.ι_desc c i) x
  have hInjective : Function.Injective f := by
    intro x y h
    obtain ⟨i, a, rfl⟩ := Concrete.colimit_exists_rep D x
    obtain ⟨j, b, rfl⟩ := Concrete.colimit_exists_rep D y
    let k := i ⊔ j
    let u : i ⟶ k := homOfLE le_sup_left
    let v : j ⟶ k := homOfLE le_sup_right
    let a' : FractionLocalizationStage A k := D.map u a
    let b' : FractionLocalizationStage A k := D.map v b
    have ha : (colimit.ι D k) a' = (colimit.ι D i) a :=
      ConcreteCategory.congr_hom (colimit.w D u) a
    have hb : (colimit.ι D k) b' = (colimit.ι D j) b :=
      ConcreteCategory.congr_hom (colimit.w D v) b
    have h' : f ((colimit.ι D k) a') = f ((colimit.ι D k) b') := by rwa [ha, hb]
    have hab := toFraction_injective A L k (by simpa only [H] using h')
    exact ha.symm.trans ((congrArg (colimit.ι D k) hab).trans hb)
  have hSurjective : Function.Surjective f := by
    intro x
    change L at x
    obtain ⟨a, b, hb⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
    let b' : {a : A // a ≠ 0} := ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp b.2⟩
    let i : FractionLocalizationIndex A := {b'}
    let B := FractionLocalizationStage A i
    let d := fractionLocalizationDenominator A i
    have hd : d = b := by simp [d, fractionLocalizationDenominator, i, b']
    let z : B := IsLocalization.mk' B a (⟨d, ⟨1, pow_one d⟩⟩ : Submonoid.powers d)
    refine ⟨(colimit.ι D i) z, ?_⟩
    rw [H]
    change toFraction A L i z = x
    rw [← hb]
    apply (IsLocalization.eq_mk'_iff_mul_eq).mpr
    rw [← hd, ← toFraction_base A L i d, ← map_mul]
    exact (congrArg (toFraction A L i) (IsLocalization.mk'_spec B a _)).trans
      (toFraction_base A L i a)
  let _ : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr ⟨hInjective, hSurjective⟩
  exact IsColimit.ofIsoColimit (colimit.isColimit D) (Cocone.ext (asIso f) (colimit.ι_desc c))

/-- The fraction field spectrum is the actual inverse limit of its
principal affine open neighbourhoods. -/
def actualFractionLocalizationSchemeCone :
    Cone ((actualFractionLocalizationRingDiagram A).op ⋙ Scheme.Spec) :=
  Scheme.Spec.mapCone (actualFractionLocalizationRingCocone A L).op

def actualFractionLocalizationSchemeCone_isLimit :
    IsLimit (actualFractionLocalizationSchemeCone A L) :=
  isLimitOfPreserves Scheme.Spec (actualFractionLocalizationRingCocone_isColimit A L).op

/-- The morphisms from all actual principal localizations to the original affine scheme. -/
def actualFractionLocalizationSchemeBase :
    ((actualFractionLocalizationRingDiagram A).op ⋙ Scheme.Spec) ⟶
      (Functor.const _).obj (Spec (CommRingCat.of A)) where
  app i := Spec.map (CommRingCat.ofHom (algebraMap A (FractionLocalizationStage A i.unop)))
  naturality := by
    intro i j u
    change Spec.map (CommRingCat.ofHom (transition A u.unop)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (FractionLocalizationStage A j.unop))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (FractionLocalizationStage A i.unop))) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact transition_base A u.unop a

/-- All original fraction-field projections retain their required maps to the domain. -/
theorem actualFractionLocalizationSchemeCone_base
    (i : (FractionLocalizationIndex A)ᵒᵖ) :
    (actualFractionLocalizationSchemeCone A L).π.app i ≫
      (actualFractionLocalizationSchemeBase A).app i =
      Spec.map (CommRingCat.ofHom (algebraMap A L)) := by
  change Spec.map (CommRingCat.ofHom (toFraction A L i.unop)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (FractionLocalizationStage A i.unop))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (toFraction_base A L i.unop)

end WP.AlgebraicGeometry.MarkedCurves
