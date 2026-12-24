import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.RingTheory.Localization.Ideal

/-! The principal open of the ambient equation is the actual principal open of the original hypersurface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

/-- The pull of an actual hypersurface ideal to a principal open yields exactly the principal open in the original hypersurface. -/
theorem relativeNodeHypersurfacePrincipalOpen_isOpenImmersion
    {A : Type} [CommRing A] (I : Ideal A) (d : A) :
    let T := Localization.Away d
    let J := I.map (algebraMap A T)
    let f := Ideal.quotientMap J (algebraMap A T) Ideal.le_comap_map
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := by
  intro T J f
  let Q := A ⧸ I
  let U := T ⧸ J
  let : Algebra Q U := Ideal.Quotient.algebraQuotientMapQuotient (p := I)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Q U)))
  let : IsLocalization.Away (Ideal.Quotient.mk I d) U := by
    change IsLocalization (Submonoid.powers (algebraMap A Q d)) U
    rw [← Algebra.algebraMapSubmonoid_powers]
    exact inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) (Submonoid.powers d))
      (Localization.Away d ⧸ I.map (algebraMap A (Localization.Away d))))
  exact IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk I d)

section Algebra

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- The canonical ring map from the original hypersurface to the precise localized equation. -/
def relativeNodeLocalizedHypersurfaceHom (g d : A) :
    (A ⧸ Ideal.span {g}) →ₐ[R]
      (Localization.Away d ⧸ Ideal.span {algebraMap A (Localization.Away d) g}) := by
  let T := Localization.Away d
  let I : Ideal A := Ideal.span {g}
  let J := I.map (algebraMap A T)
  have hJ : J = Ideal.span {algebraMap A T g} := by
    change (Ideal.span ({g} : Set A)).map (algebraMap A T) = _
    rw [Ideal.map_span, Set.image_singleton]
  exact (Ideal.quotientEquivAlgOfEq R hJ).toAlgHom.comp
    (Ideal.quotientMapₐ J (IsScalarTower.toAlgHom R A T) Ideal.le_comap_map)

/-- The canonical localized hypersurface map sends the original sections to their true localized values. -/
theorem relativeNodeLocalizedHypersurfaceHom_mk (g d x : A) :
    relativeNodeLocalizedHypersurfaceHom (R := R) g d (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away d) x) := by
  unfold relativeNodeLocalizedHypersurfaceHom
  rw [AlgHom.comp_apply, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
  rfl

/-- The canonical map from the precisely localized equation is an actual principal open immersion of the old hypersurface. -/
theorem relativeNodeLocalizedHypersurfaceHom_isOpenImmersion (g d : A) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (relativeNodeLocalizedHypersurfaceHom (R := R) g d).toRingHom)) := by
  unfold relativeNodeLocalizedHypersurfaceHom
  let T := Localization.Away d
  let I : Ideal A := Ideal.span {g}
  let J := I.map (algebraMap A T)
  let e : (T ⧸ J) ≃ₐ[R] (T ⧸ Ideal.span {algebraMap A T g}) :=
    Ideal.quotientEquivAlgOfEq R (by
      change (Ideal.span ({g} : Set A)).map (algebraMap A T) = _
      rw [Ideal.map_span, Set.image_singleton])
  let f := Ideal.quotientMap J (algebraMap A T) Ideal.le_comap_map
  have he : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
    exact isIso_SpecMap_iff.mpr e.bijective
  have hf : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) :=
    relativeNodeHypersurfacePrincipalOpen_isOpenImmersion I d
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (e.toRingHom.comp f)))
  rw [show CommRingCat.ofHom (e.toRingHom.comp f) = CommRingCat.ofHom f ≫ CommRingCat.ofHom e.toRingHom from rfl,
    Spec.map_comp]
  infer_instance

end Algebra

end WP.AlgebraicGeometry
