import Mathlib.AlgebraicGeometry.Pullbacks

/-! Exact scalar towers for the original constant schemes and their automorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D T : Type} [CommRing K] [CommRing D] [CommRing T] [Algebra K D] [Algebra K T]
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private abbrev aD := Spec.algebraMap K D
private abbrev aT := Spec.algebraMap K T
private abbrev u (x : D →ₐ[K] T) := Spec.map (CommRingCat.ofHom x.toRingHom)

private theorem tower (x : D →ₐ[K] T) : u x ≫ aD (K := K) (D := D) = aT := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext x.commutes

/-- The original affine base-change arrow on a constant scheme. -/
def actualConstantSchemeTestMorphism (x : D →ₐ[K] T) :
    pullback (aT (K := K) (T := T)) q ⟶ pullback (aD (K := K) (D := D)) q :=
  pullback.map aT q aD q (u x) (𝟙 X) (𝟙 _)
    (by simpa only [Category.comp_id] using (tower x).symm)
    (by simp)

@[reassoc (attr := simp)]
theorem actualConstantSchemeTestMorphism_fst (x : D →ₐ[K] T) :
    actualConstantSchemeTestMorphism q x ≫ pullback.fst aD q = pullback.fst aT q ≫ u x :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem actualConstantSchemeTestMorphism_snd (x : D →ₐ[K] T) :
    actualConstantSchemeTestMorphism q x ≫ pullback.snd aD q = pullback.snd aT q := by
  simp [actualConstantSchemeTestMorphism]

/-- The actual constant scheme base change is Cartesian over the exact scalar tower. -/
theorem actualConstantSchemeTestMorphism_isPullback (x : D →ₐ[K] T) :
    IsPullback (pullback.fst aT q) (actualConstantSchemeTestMorphism q x)
      (u x) (pullback.fst aD q) := by
  let e := pullbackRightPullbackFstIso aD q (u x) ≪≫ pullback.congrHom (tower x) rfl
  have h₁ : e.hom ≫ pullback.fst aT q = pullback.fst (u x) (pullback.fst aD q) := by
    simp [e]
  have h₂ : e.hom ≫ actualConstantSchemeTestMorphism q x =
      pullback.snd (u x) (pullback.fst aD q) := by
    apply pullback.hom_ext
    · rw [Category.assoc, actualConstantSchemeTestMorphism_fst, ← Category.assoc, h₁]
      exact pullback.condition
    · simp [e]
  refine IsPullback.of_iso_pullback ⟨(actualConstantSchemeTestMorphism_fst q x).symm⟩
    e.symm ?_ ?_
  · rw [← h₁, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · rw [← h₂, Iso.symm_hom, Iso.inv_hom_id_assoc]

private abbrev Y := pullback (aD (K := K) (D := D)) q
private abbrev Y' := pullback (aT (K := K) (T := T)) q

/-- Preserve an actual automorphism of the constant scheme under an arbitrary scalar test. -/
def actualConstantSchemeAutomorphismSpecialization (x : D →ₐ[K] T)
    (a : Y (D := D) q ≅ Y (D := D) q)
    (ha : a.hom ≫ pullback.fst aD q = pullback.fst aD q) :
    Y' (T := T) q ≅ Y' (T := T) q := by
  let h := actualConstantSchemeTestMorphism_isPullback q x
  let π : Y' (T := T) q ⟶ Spec (CommRingCat.of T) :=
    pullback.fst (aT (K := K) (T := T)) q
  let g : Y' (T := T) q ⟶ Y (D := D) q := actualConstantSchemeTestMorphism q x
  have hh : a.inv ≫ pullback.fst aD q = pullback.fst aD q :=
    ((cancel_epi a.hom).mp (by rw [Iso.hom_inv_id_assoc, ha]))
  let i := h.lift π (g ≫ a.hom)
    (by rw [Category.assoc, ha, actualConstantSchemeTestMorphism_fst])
  let j := h.lift π (g ≫ a.inv)
    (by rw [Category.assoc, hh, actualConstantSchemeTestMorphism_fst])
  have hi₁ : i ≫ π = π := h.lift_fst _ _ _
  have hj₁ : j ≫ π = π := h.lift_fst _ _ _
  have hi₂ : i ≫ g = g ≫ a.hom := h.lift_snd _ _ _
  have hj₂ : j ≫ g = g ≫ a.inv := h.lift_snd _ _ _
  refine ⟨i, j, ?_, ?_⟩
  · apply h.hom_ext
    · change (i ≫ j) ≫ π = 𝟙 _ ≫ π
      rw [Category.assoc, hj₁, hi₁, Category.id_comp]
    · change (i ≫ j) ≫ g = 𝟙 _ ≫ g
      rw [Category.assoc, hj₂, ← Category.assoc, hi₂, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply h.hom_ext
    · change (j ≫ i) ≫ π = 𝟙 _ ≫ π
      rw [Category.assoc, hi₁, hj₁, Category.id_comp]
    · change (j ≫ i) ≫ g = 𝟙 _ ≫ g
      rw [Category.assoc, hi₂, ← Category.assoc, hj₂, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]

@[reassoc]
theorem actualConstantSchemeAutomorphismSpecialization_over (x : D →ₐ[K] T)
    (a : Y (D := D) q ≅ Y (D := D) q)
    (ha : a.hom ≫ pullback.fst aD q = pullback.fst aD q) :
    (actualConstantSchemeAutomorphismSpecialization q x a ha).hom ≫ pullback.fst aT q =
      pullback.fst aT q :=
  (actualConstantSchemeTestMorphism_isPullback q x).lift_fst _ _ _

@[reassoc]
theorem actualConstantSchemeAutomorphismSpecialization_compatibility (x : D →ₐ[K] T)
    (a : Y (D := D) q ≅ Y (D := D) q)
    (ha : a.hom ≫ pullback.fst aD q = pullback.fst aD q) :
    (actualConstantSchemeAutomorphismSpecialization q x a ha).hom ≫
        actualConstantSchemeTestMorphism q x =
      actualConstantSchemeTestMorphism q x ≫ a.hom :=
  (actualConstantSchemeTestMorphism_isPullback q x).lift_snd _ _ _

end WP.AlgebraicGeometry.MarkedCurves
