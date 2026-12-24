import Papers.WP.Proof.AlgebraicGeometry.ActualConstantSchemeAutomorphismBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Morphisms and sections on the same original constant schemes after coefficient change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D T : Type} [CommRing K] [CommRing D] [CommRing T] [Algebra K D] [Algebra K T]
    {X Y : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K)}

private abbrev aD := Spec.algebraMap K D
private abbrev aT := Spec.algebraMap K T

/-- Change the original scheme morphism to the same affine coefficients on source and target. -/
def actualConstantSchemeMorphism (i : X ⟶ Y) (hi : i ≫ p = q) :
    pullback (aD (K := K) (D := D)) q ⟶ pullback (aD (K := K) (D := D)) p :=
  pullback.lift (pullback.fst aD q) (pullback.snd aD q ≫ i) (by
    rw [Category.assoc, hi, pullback.condition])

@[reassoc (attr := simp)]
theorem actualConstantSchemeMorphism_fst (i : X ⟶ Y) (hi : i ≫ p = q) :
    actualConstantSchemeMorphism (D := D) i hi ≫ pullback.fst aD p = pullback.fst aD q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem actualConstantSchemeMorphism_snd (i : X ⟶ Y) (hi : i ≫ p = q) :
    actualConstantSchemeMorphism (D := D) i hi ≫ pullback.snd aD p = pullback.snd aD q ≫ i :=
  pullback.lift_snd _ _ _

/-- The original morphism is recovered by the Cartesian square along the original projection. -/
theorem actualConstantSchemeMorphism_isPullback (i : X ⟶ Y) (hi : i ≫ p = q) :
    IsPullback (actualConstantSchemeMorphism (D := D) i hi)
      (pullback.snd aD q) (pullback.snd aD p) i := by
  refine IsPullback.of_right ?_ (actualConstantSchemeMorphism_snd i hi)
    (IsPullback.of_hasPullback aD p)
  rw [actualConstantSchemeMorphism_fst, hi]
  exact IsPullback.of_hasPullback aD q

/-- The actual closed subscheme remains closed after changing coefficients. -/
theorem actualConstantSchemeMorphism_isClosedImmersion
    (i : X ⟶ Y) [IsClosedImmersion i] (hi : i ≫ p = q) :
    IsClosedImmersion (actualConstantSchemeMorphism (D := D) i hi) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (actualConstantSchemeMorphism_isPullback i hi).flip inferInstance

/-- The same original morphism commutes with the actual maps of a coefficient tower. -/
@[reassoc]
theorem actualConstantSchemeMorphism_natural (i : X ⟶ Y) (hi : i ≫ p = q)
    (x : D →ₐ[K] T) :
    actualConstantSchemeMorphism (D := T) i hi ≫ actualConstantSchemeTestMorphism p x =
      actualConstantSchemeTestMorphism q x ≫ actualConstantSchemeMorphism (D := D) i hi := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualConstantSchemeTestMorphism_fst,
      actualConstantSchemeMorphism_fst, actualConstantSchemeMorphism_fst_assoc]
  · simp only [Category.assoc, actualConstantSchemeTestMorphism_snd,
      actualConstantSchemeTestMorphism_snd_assoc, actualConstantSchemeMorphism_snd]

/-- The original marked section on the same constant scheme. -/
def actualConstantSchemeSection (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : s ≫ q = 𝟙 _) : Spec (CommRingCat.of D) ⟶ pullback (aD (K := K) (D := D)) q :=
  pullback.lift (𝟙 _) (aD ≫ s) (by
    simp only [Category.id_comp, Category.assoc, hs, Category.comp_id])

@[reassoc (attr := simp)]
theorem actualConstantSchemeSection_fst (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : s ≫ q = 𝟙 _) :
    actualConstantSchemeSection (D := D) s hs ≫ pullback.fst aD q = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem actualConstantSchemeSection_snd (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : s ≫ q = 𝟙 _) :
    actualConstantSchemeSection (D := D) s hs ≫ pullback.snd aD q = aD ≫ s :=
  pullback.lift_snd _ _ _

/-- Coefficient towers take the actual section to the same original point. -/
@[reassoc]
theorem actualConstantSchemeSection_natural (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : s ≫ q = 𝟙 _) (x : D →ₐ[K] T) :
    actualConstantSchemeSection (D := T) s hs ≫ actualConstantSchemeTestMorphism q x =
      Spec.map (CommRingCat.ofHom x.toRingHom) ≫ actualConstantSchemeSection (D := D) s hs := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualConstantSchemeTestMorphism_fst,
      actualConstantSchemeSection_fst, actualConstantSchemeSection_fst_assoc,
      Category.comp_id]
  · have h : Spec.map (CommRingCat.ofHom x.toRingHom) ≫ aD (K := K) (D := D) =
        aT (K := K) (T := T) := by
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext x.commutes)
    simp only [Category.assoc, actualConstantSchemeTestMorphism_snd,
      actualConstantSchemeSection_snd]
    rw [← Category.assoc, h]

end WP.AlgebraicGeometry.MarkedCurves
