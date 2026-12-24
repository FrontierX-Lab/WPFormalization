import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Away.Basic

/-! The actual affine immersion's localized hypersurface is the corresponding original principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

@[simp]
theorem relativeNodeAmbientAwayHom_map (f : A →ₐ[R] B) (d a : A) :
    Localization.awayMapₐ f d (algebraMap A (Localization.Away d) a) =
      algebraMap B (Localization.Away (f d)) (f a) :=
  IsLocalization.map_eq (M := Submonoid.powers d) (T := Submonoid.powers (f d))
    (Submonoid.map_le_iff_le_comap.mp (Submonoid.map_powers f.toRingHom d).le) a

/-- Surjectivity is preserved on the actual pair of corresponding affine principal opens. -/
theorem relativeNodeAmbientAwayHom_surjective (f : A →ₐ[R] B) (surj : Function.Surjective f) (d : A) :
    Function.Surjective (Localization.awayMapₐ f d) := by
  refine Localization.awayMap_surjective_iff.mpr (fun a => ?_)
  obtain ⟨b, hb⟩ := surj a
  exact ⟨b, 0, by simpa using hb⟩

/-- The kernel on the actual principal opens is the localization of the original defining ideal. -/
theorem relativeNodeAmbientAwayHom_ker (f : A →ₐ[R] B) (d : A) :
    RingHom.ker (Localization.awayMapₐ f d).toRingHom =
      (RingHom.ker f.toRingHom).map (algebraMap A (Localization.Away d)) :=
  IsLocalization.ker_map (S := Localization.Away d) (Localization.Away (f d)) f.toRingHom
    (Submonoid.map_powers f.toRingHom d)

/-- An exact principal ambient equation identifies its literal quotient with the original target principal open. -/
def relativeNodePrincipalAmbientQuotientEquiv
    (f : A →ₐ[R] B) (surj : Function.Surjective f) (d : A) (g : Localization.Away d)
    (hg : (RingHom.ker f.toRingHom).map (algebraMap A (Localization.Away d)) = Ideal.span {g}) :
    (Localization.Away d ⧸ Ideal.span {g}) ≃ₐ[R] Localization.Away (f d) :=
  (Ideal.quotientEquivAlgOfEq R ((relativeNodeAmbientAwayHom_ker f d).trans hg).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (relativeNodeAmbientAwayHom_surjective f surj d))

@[simp]
theorem relativeNodePrincipalAmbientQuotientEquiv_mk
    (f : A →ₐ[R] B) (surj : Function.Surjective f) (d : A) (g : Localization.Away d)
    (hg : (RingHom.ker f.toRingHom).map (algebraMap A (Localization.Away d)) = Ideal.span {g})
    (x : Localization.Away d) :
    relativeNodePrincipalAmbientQuotientEquiv f surj d g hg (Ideal.Quotient.mk (Ideal.span {g}) x) =
      Localization.awayMapₐ f d x := rfl

end WP.AlgebraicGeometry
