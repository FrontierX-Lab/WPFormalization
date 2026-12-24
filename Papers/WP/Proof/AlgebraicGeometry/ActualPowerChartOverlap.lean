import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Comparing two maps into different basic opens of the same Proj
by their actual ratios of homogeneous sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A B : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
    {G : ℕ → Submodule R A} [GradedAlgebra G] {d : ℕ} {s t : A}

/-- A fraction in the fixed linear system, with exponent one. -/
def actualPowerRatio (hs : s ∈ G d) (x : G d) : Away G s :=
  Away.mk G hs 1 x.val (by rw [one_smul]; exact x.property)

private theorem ratio_pow (hs : s ∈ G d) (ht : t ∈ G d) :
    actualPowerRatio hs ⟨t, ht⟩ ^ d = Away.isLocalizationElem hs ht := by
  apply HomogeneousLocalization.val_injective
  simp only [actualPowerRatio, Away.isLocalizationElem, val_pow, Away.val_mk,
    Localization.mk_pow, pow_one]
  rfl

/-- Cross multiplication on the literal intersection of the two charts. -/
theorem actualPowerRatio_overlap (hs : s ∈ G d) (ht : t ∈ G d) (x : G d) :
    awayMap G ht (rfl : s * t = s * t) (actualPowerRatio hs ⟨t, ht⟩) *
      awayMap G hs (mul_comm s t) (actualPowerRatio ht x) =
        awayMap G ht (rfl : s * t = s * t) (actualPowerRatio hs x) := by
  apply HomogeneousLocalization.val_injective
  simp only [actualPowerRatio, val_mul, awayMap_mk, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ac_rfl

/-- On the overlap the transition ratio is invertible. -/
theorem actualPowerRatio_isUnit (hs : s ∈ G d) (ht : t ∈ G d) (hd : 0 < d) :
    IsUnit (awayMap G ht (rfl : s * t = s * t) (actualPowerRatio hs ⟨t, ht⟩)) := by
  let := (awayMap G ht (rfl : s * t = s * t)).toAlgebra
  let := Away.isLocalization_mul hs ht (rfl : s * t = s * t) hd.ne'
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Away G (s * t))
    (Away.isLocalizationElem hs ht)
  rw [← ratio_pow, map_pow] at hu
  exact isUnit_of_dvd_unit (dvd_pow_self _ hd.ne') hu

private abbrev scalars (G : ℕ → Submodule R A) [GradedAlgebra G] (s : A) :=
  (fromZeroRingHom G (Submonoid.powers s)).comp (algebraMap R (G 0))

/-- The second chart is detected by its ratios and the coefficient ring. -/
def actualPowerRatioGenerates (hs : s ∈ G d) : Prop :=
  ∀ {T : Type} [CommRing T] (f g : Away G s →+* T),
    f.comp (scalars G s) = g.comp (scalars G s) →
    (∀ x : G d, f (actualPowerRatio hs x) = g (actualPowerRatio hs x)) → f = g

set_option maxHeartbeats 750000 in
-- The comparison factors through the actual homogeneous localization at the product.
/-- If the two systems agree after a change of denominator, the
associated maps into Proj coincide, including the scheme structures. -/
theorem actualPowerRatio_compare (hs : s ∈ G d) (ht : t ∈ G d) (hd : 0 < d)
    (f : Away G s →+* B) (g : Away G t →+* B) (hgen : actualPowerRatioGenerates ht)
    (hc : f.comp (scalars G s) = g.comp (scalars G t))
    (hu : IsUnit (f (actualPowerRatio hs ⟨t, ht⟩)))
    (he : ∀ x : G d, f (actualPowerRatio hs ⟨t, ht⟩) * g (actualPowerRatio ht x) =
      f (actualPowerRatio hs x)) :
    Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι G s hs hd =
      Spec.map (CommRingCat.ofHom g) ≫ Proj.awayι G t ht hd := by
  let a := awayMap G ht (rfl : s * t = s * t)
  let b := awayMap G hs (mul_comm s t)
  let := a.toAlgebra
  let := Away.isLocalization_mul hs ht (rfl : s * t = s * t) hd.ne'
  have hunit : IsUnit (f (Away.isLocalizationElem hs ht)) := by
    rw [← ratio_pow, map_pow]
    exact hu.pow d
  let p : Away G (s * t) →+* B := IsLocalization.Away.lift _ hunit
  have ha : p.comp a = f := IsLocalization.Away.lift_comp _ hunit
  have hb : p.comp b = g := by
    apply hgen
    · rw [← hc, ← ha]
      apply RingHom.ext
      intro r
      simp only [scalars, RingHom.comp_apply, a, b, awayMap_fromZeroRingHom]
    · intro x
      apply hu.mul_left_cancel
      rw [he, ← ha, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
      exact congrArg p (actualPowerRatio_overlap hs ht x)
  rw [← ha, ← hb]
  change Spec.map (CommRingCat.ofHom a ≫ CommRingCat.ofHom p) ≫ _ =
    Spec.map (CommRingCat.ofHom b ≫ CommRingCat.ofHom p) ≫ _
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  unfold a b
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

end WP.AlgebraicGeometry.MarkedCurves
