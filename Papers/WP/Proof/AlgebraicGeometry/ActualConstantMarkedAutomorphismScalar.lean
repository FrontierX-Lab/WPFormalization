import Papers.WP.Proof.AlgebraicGeometry.ActualConstantSchemeMorphismBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantSchemeFieldSectionTests

/-! Marked sections and reductions persist under actual scalar tests of a constant scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D T : Type} [Field K] [CommRing D] [CommRing T] [Algebra K D] [Algebra K T]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private abbrev aD := Spec.algebraMap K D
private abbrev aT := Spec.algebraMap K T
private abbrev Y := pullback (aD (K := K) (D := D)) q

/-- Restricting along a genuine field point of the scalar change gives
the original composite test on the actual constant scheme. -/
theorem actualConstantSchemeFieldTest_comp (x : D →ₐ[K] T) (p : T →ₐ[K] K) :
    actualConstantSchemeFieldTest q p ≫ actualConstantSchemeTestMorphism q x =
      actualConstantSchemeFieldTest q (p.comp x) := by
  apply pullback.hom_ext
  · rw [Category.assoc, actualConstantSchemeTestMorphism_fst, ← Category.assoc]
    unfold actualConstantSchemeFieldTest
    rw [pullback.lift_fst, pullback.lift_fst, Category.assoc]
    change q ≫ Spec.map (CommRingCat.ofHom p.toRingHom) ≫
      Spec.map (CommRingCat.ofHom x.toRingHom) = _
    rw [← Spec.map_comp]
    rfl
  · simp only [Category.assoc, actualConstantSchemeTestMorphism_snd,
      actualConstantSchemeFieldTest, pullback.lift_snd]

variable (a : Y (D := D) q ≅ Y (D := D) q)
    (ha : a.hom ≫ pullback.fst aD q = pullback.fst aD q)

/-- Any original marked section preserved by the universal action is preserved
by the actual specialized action over the same tested coefficients. -/
theorem actualConstantSchemeAutomorphismSpecialization_mark (x : D →ₐ[K] T)
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _)
    (h : actualConstantSchemeSection (D := D) s hs ≫ a.hom =
      actualConstantSchemeSection (D := D) s hs) :
    actualConstantSchemeSection (D := T) s hs ≫
        (actualConstantSchemeAutomorphismSpecialization q x a ha).hom =
      actualConstantSchemeSection (D := T) s hs := by
  let u := actualConstantSchemeTestMorphism q x
  let v := actualConstantSchemeAutomorphismSpecialization q x a ha
  let j := actualConstantSchemeSection (D := T) s hs
  let hPB := actualConstantSchemeTestMorphism_isPullback q x
  change j ≫ v.hom = j
  apply hPB.hom_ext
  · rw [Category.assoc, actualConstantSchemeAutomorphismSpecialization_over]
  · change (j ≫ v.hom) ≫ u = j ≫ u
    have hx := actualConstantSchemeSection_natural s hs x
    have hc := actualConstantSchemeAutomorphismSpecialization_compatibility q x a ha
    rw [Category.assoc, hc, ← Category.assoc j, hx, Category.assoc, h]

/-- Two test actions with the same scalar field point induce the same
morphism on the actual closed-field fibre. -/
theorem actualConstantSchemeAutomorphismSpecialization_fieldReduction
    (x y : D →ₐ[K] T) (p : T →ₐ[K] K) (h : p.comp x = p.comp y) :
    actualConstantSchemeFieldTest q p ≫
        (actualConstantSchemeAutomorphismSpecialization q x a ha).hom =
      actualConstantSchemeFieldTest q p ≫
        (actualConstantSchemeAutomorphismSpecialization q y a ha).hom := by
  let i := actualConstantSchemeFieldTest q p
  let f := actualConstantSchemeAutomorphismSpecialization q x a ha
  let g := actualConstantSchemeAutomorphismSpecialization q y a ha
  apply pullback.hom_ext
  · simp only [Category.assoc, actualConstantSchemeAutomorphismSpecialization_over]
  · have hfst (t : D →ₐ[K] T) : actualConstantSchemeTestMorphism q t ≫ pullback.snd aD q =
        pullback.snd aT q := actualConstantSchemeTestMorphism_snd q t
    have hx : i ≫ actualConstantSchemeTestMorphism q x =
        actualConstantSchemeFieldTest q (p.comp x) := actualConstantSchemeFieldTest_comp q x p
    have hy : i ≫ actualConstantSchemeTestMorphism q y =
        actualConstantSchemeFieldTest q (p.comp y) := actualConstantSchemeFieldTest_comp q y p
    have hfx := actualConstantSchemeAutomorphismSpecialization_compatibility q x a ha
    have hgy := actualConstantSchemeAutomorphismSpecialization_compatibility q y a ha
    change (i ≫ f.hom) ≫ pullback.snd aT q = (i ≫ g.hom) ≫ pullback.snd aT q
    calc
      _ = i ≫ (f.hom ≫ actualConstantSchemeTestMorphism q x) ≫ pullback.snd aD q := by
        rw [Category.assoc, Category.assoc, hfst]
      _ = (i ≫ actualConstantSchemeTestMorphism q x) ≫ a.hom ≫ pullback.snd aD q := by
        rw [hfx, Category.assoc, Category.assoc]
      _ = (i ≫ actualConstantSchemeTestMorphism q y) ≫ a.hom ≫ pullback.snd aD q := by
        rw [hx, hy, h]
      _ = i ≫ (g.hom ≫ actualConstantSchemeTestMorphism q y) ≫ pullback.snd aD q := by
        rw [hgy, Category.assoc, Category.assoc]
      _ = (i ≫ g.hom) ≫ pullback.snd aT q := by rw [Category.assoc, Category.assoc, hfst]

/-- An intertwining equation for the original scheme arrows persists on
the literal Cartesian schemes after any coefficient test. -/
theorem actualConstantSchemeAutomorphismSpecialization_intertwines
    {P : Scheme.{0}} (p : P ⟶ Spec (CommRingCat.of K)) (i : X ⟶ P) (hi : i ≫ p = q)
    (b : pullback (aD (K := K) (D := D)) p ≅ pullback (aD (K := K) (D := D)) p)
    (h : a.hom ≫ actualConstantSchemeMorphism (D := D) i hi =
      actualConstantSchemeMorphism (D := D) i hi ≫ b.hom)
    (x : D →ₐ[K] T)
    (b' : pullback (aT (K := K) (T := T)) p ≅ pullback (aT (K := K) (T := T)) p)
    (hb' : b'.hom ≫ pullback.fst aT p = pullback.fst aT p)
    (hc : b'.hom ≫ actualConstantSchemeTestMorphism p x =
      actualConstantSchemeTestMorphism p x ≫ b.hom) :
    (actualConstantSchemeAutomorphismSpecialization q x a ha).hom ≫
      actualConstantSchemeMorphism (D := T) i hi =
    actualConstantSchemeMorphism (D := T) i hi ≫ b'.hom := by
  let s := actualConstantSchemeTestMorphism q x
  let t := actualConstantSchemeTestMorphism p x
  let j := actualConstantSchemeMorphism (D := D) i hi
  let k := actualConstantSchemeMorphism (D := T) i hi
  let v := actualConstantSchemeAutomorphismSpecialization q x a ha
  have hSquare : k ≫ t = s ≫ j := actualConstantSchemeMorphism_natural i hi x
  have hv : v.hom ≫ s = s ≫ a.hom :=
    actualConstantSchemeAutomorphismSpecialization_compatibility q x a ha
  change v.hom ≫ k = k ≫ b'.hom
  apply (actualConstantSchemeTestMorphism_isPullback p x).hom_ext
  · simp only [Category.assoc, k, v, hb', actualConstantSchemeMorphism_fst,
      actualConstantSchemeAutomorphismSpecialization_over]
  · change (v.hom ≫ k) ≫ t = (k ≫ b'.hom) ≫ t
    calc
      _ = v.hom ≫ (s ≫ j) := by rw [Category.assoc, hSquare]
      _ = s ≫ (a.hom ≫ j) := by rw [← Category.assoc, hv, Category.assoc]
      _ = (k ≫ t) ≫ b.hom := by rw [h, ← Category.assoc, ← hSquare]
      _ = (k ≫ b'.hom) ≫ t := by rw [Category.assoc, Category.assoc, hc]

end WP.AlgebraicGeometry.MarkedCurves
