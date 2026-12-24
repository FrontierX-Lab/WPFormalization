import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Test properness using valuation subrings of algebraically closed fields.
We specialize the geometric point using a local valuation above its image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- Only valuation rings in algebraically closed fraction fields. -/
def geometricValuationLift : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K)
    (a : Spec (CommRingCat.of K) ⟶ X) (b : Spec (CommRingCat.of V) ⟶ Y),
    a ≫ f = Spec.algebraMap V K ≫ b →
    ∃ l : Spec (CommRingCat.of V) ⟶ X, Spec.algebraMap V K ≫ l = a ∧ l ≫ f = b

theorem geometricValuationLift_specializing (hf : geometricValuationLift f) :
    SpecializingMap f := by
  intro x y h
  let K := AlgebraicClosure (X.residueField x)
  let k := CommRingCat.ofHom (algebraMap (X.residueField x) K)
  let u := Y.presheaf.stalkSpecializes h ≫ f.stalkMap x ≫ X.residue x ≫ k
  obtain ⟨V, hv, hl⟩ := exists_factor_valuationRing u.hom
  let t : Y.presheaf.stalk y ⟶ CommRingCat.of V := CommRingCat.ofHom (u.hom.codRestrict _ hv)
  let a := Spec.map k ≫ X.fromSpecResidueField x
  let b := Spec.map t ≫ Y.fromSpecStalk y
  have hw : a ≫ f = Spec.algebraMap V K ≫ b := by
    rw [show a = _ ≫ _ from rfl, Category.assoc, Scheme.fromSpecResidueField, Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h]
    dsimp only [b, Spec.algebraMap]
    simp only [← Spec.map_comp_assoc]
    rfl
  obtain ⟨l, h₁, h₂⟩ := hf V a b hw
  refine ⟨l (closedPoint V), ?_, ?_⟩
  · have hx : l (Spec.algebraMap V K (closedPoint K)) = x := by
      rw [← Scheme.Hom.comp_apply, h₁]
      exact X.fromSpecResidueField_apply x _
    exact Eq.mp (congrArg (fun z : X => z ⤳ l (closedPoint V)) hx)
      ((specializes_closedPoint _).map l.continuous)
  · have hb : Spec.map t (closedPoint V) = closedPoint (Y.presheaf.stalk y) :=
      comap_closedPoint (S := V) (u.hom.codRestrict V.toSubring hv)
    rw [← Scheme.Hom.comp_apply, h₂]
    change Y.fromSpecStalk y (Spec.map t (closedPoint V)) = y
    rw [hb, Y.fromSpecStalk_closedPoint]

theorem geometricValuationLift_criterion (hf : geometricValuationLift f) :
    ValuativeCriterion.Existence f := by
  apply ValuativeCriterion.Existence.of_specializingMap
  intro X' Y' b a c H
  have hp := H.flip
  apply geometricValuationLift_specializing
  intro K _ _ V u v hu
  obtain ⟨l, hl, ht⟩ := hf V (u ≫ b) (v ≫ a) (by
    rw [Category.assoc, hp.w, ← Category.assoc, hu, Category.assoc])
  refine ⟨hp.lift l v ht, ?_, hp.lift_snd _ _ _⟩
  apply hp.hom_ext
  · rw [Category.assoc, hp.lift_fst, hl]
  · rw [Category.assoc, hp.lift_snd, hu]

theorem finite_of_geometricValuationLift [IsAffineHom f] [LocallyOfFiniteType f]
    [LocallyQuasiFinite f] (hf : geometricValuationLift f) : IsFinite f :=
  (IsFinite.iff_isProper_and_locallyQuasiFinite f).mpr
    ⟨IsProper.of_valuativeCriterion f (ValuativeCriterion.iff.mpr
      ⟨geometricValuationLift_criterion f hf, IsSeparated.valuativeCriterion f⟩), inferInstance⟩

end WP.AlgebraicGeometry.MarkedCurves
