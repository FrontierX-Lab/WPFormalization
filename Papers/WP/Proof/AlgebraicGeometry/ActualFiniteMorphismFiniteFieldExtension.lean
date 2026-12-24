import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageFiniteMorphism
import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientAffineLimit
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Finite maps over an algebraic field extension already exist over a
literal finite intermediate coefficient field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K L : Type) [Field K] [Field L] [Algebra K L]

private abbrev coefficientFieldDiagram := (affineFiniteCoefficientRingDiagram K L).op ⋙ Scheme.Spec

/-- The original structure maps of the finite intermediate coefficient fields. -/
def actualFiniteFieldExtensionSchemeBase :
    coefficientFieldDiagram K L ⟶ (Functor.const ((Finset L)ᵒᵖ)).obj
      (Spec (CommRingCat.of K)) where
  app s := Spec.map (CommRingCat.ofHom (algebraMap K (affineFiniteCoefficientAlgebra K L s.unop)))
  naturality := by
    intro i j v
    change Spec.map ((affineFiniteCoefficientRingDiagram K L).map v.unop) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (affineFiniteCoefficientAlgebra K L j.unop))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (affineFiniteCoefficientAlgebra K L i.unop))) ≫
        𝟙 (Spec (CommRingCat.of K))
    rw [Category.comp_id, ← Spec.map_comp]
    apply congrArg Spec.map
    ext
    rfl

theorem actualFiniteFieldExtensionSchemeBase_cone (i : (Finset L)ᵒᵖ) :
    (affineFiniteCoefficientSchemeCone K L).π.app i ≫
      (actualFiniteFieldExtensionSchemeBase K L).app i =
    Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  change Spec.map (CommRingCat.ofHom (affineFiniteCoefficientAlgebra K L i.unop).val.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (affineFiniteCoefficientAlgebra K L i.unop))) = _
  rw [← Spec.map_comp]
  rfl

/-- Each literal finite coefficient algebra of an algebraic field extension
is a finite-dimensional intermediate field. -/
theorem actualFiniteCoefficientAlgebra_isField_finite [Algebra.IsAlgebraic K L] (s : Finset L) :
    IsField (affineFiniteCoefficientAlgebra K L s) ∧
      Module.Finite K (affineFiniteCoefficientAlgebra K L s) := by
  let : Module.Finite K (affineFiniteCoefficientAlgebra K L s) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun x _ ↦
      Algebra.IsIntegral.isIntegral (R := K) x
  exact ⟨isField_of_isIntegral_of_isField' (Field.toIsField K), inferInstance⟩

private abbrev baseChangeCone {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) :=
  actualBaseChangedAffineTransitionCone (coefficientFieldDiagram K L)
    (actualFiniteFieldExtensionSchemeBase K L) p (affineFiniteCoefficientSchemeCone K L)
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) (actualFiniteFieldExtensionSchemeBase_cone K L)

set_option maxHeartbeats 1200000 in
-- The comparison retains both actual field structure maps and the given finite map.
/-- An actual finite morphism over an algebraic field extension descends
with its literal comparison, to one finite intermediate coefficient field. -/
theorem exists_actualFiniteMorphism_over_finiteFieldExtension [Algebra.IsAlgebraic K L]
    {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) (r : Y ⟶ Spec (CommRingCat.of K))
    [IsProper p] [IsProper r] [LocallyOfFinitePresentation r]
    (f : pullback (Spec.map (CommRingCat.ofHom (algebraMap K L))) p ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K L))) r)
    (hf : f ≫ pullback.fst _ _ = pullback.fst _ _) [IsFinite f] :
    ∃ i : (Finset L)ᵒᵖ, let s := (actualFiniteFieldExtensionSchemeBase K L).app i
      IsField (affineFiniteCoefficientAlgebra K L i.unop) ∧
      Module.Finite K (affineFiniteCoefficientAlgebra K L i.unop) ∧
      ∃ a : pullback s p ⟶ pullback s r,
        IsFinite a ∧ a ≫ pullback.fst s r = pullback.fst s p ∧
          (baseChangeCone K L p).π.app i ≫ a = f ≫ (baseChangeCone K L r).π.app i := by
  classical
  let D := coefficientFieldDiagram K L
  let t := actualFiniteFieldExtensionSchemeBase K L
  let c := affineFiniteCoefficientSchemeCone K L
  let q := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have _ {i j : (Finset L)ᵒᵖ} (v : i ⟶ j) : IsAffineHom (D.map v) := by
    change IsAffineHom (Spec.map ((affineFiniteCoefficientRingDiagram K L).map v.unop))
    infer_instance
  have _ (i : (Finset L)ᵒᵖ) : IsAffine (D.obj i) := by
    change IsAffine (Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K L i.unop)))
    infer_instance
  obtain ⟨i, a, hFin, ha, hRead⟩ := exists_actualBaseChangedFiniteMorphism_at_finiteStage
    D t r p c q (actualFiniteFieldExtensionSchemeBase_cone K L)
    (affineFiniteCoefficientSchemeCone_isLimit K L) f hf
  obtain ⟨hField, hFinite⟩ := actualFiniteCoefficientAlgebra_isField_finite K L i.unop
  exact ⟨i, hField, hFinite, a, hFin, ha, hRead⟩

end WP.AlgebraicGeometry.MarkedCurves
