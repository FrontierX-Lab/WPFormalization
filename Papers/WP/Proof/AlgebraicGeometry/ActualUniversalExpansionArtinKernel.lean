import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedMinimalArtinTest
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldRigidity

/-! A failure of rigidity on an arbitrary base survives on a principal small extension,
including the equation with the actual pulled contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)
private abbrev A := actualMarkedFamilyOfUniversalSection F s
private abbrev u := actualUniversalExpansionToOriginal F s

variable (a : A F s ⟶ A F s) (ha : a.iso.hom ≫ u F s = u F s)

include ha in
private theorem over_original {T : Scheme.{0}} (y : T ⟶ S) :
    ((cartesianStableFamilyFunctor y).map a).iso.hom ≫
        pullback.fst (A F s).prestable.projection y ≫ u F s =
      pullback.fst (A F s).prestable.projection y ≫ u F s := by
  let P := (A F s).prestable
  have he : ((cartesianStableFamilyFunctor y).map a).iso.hom ≫ pullback.fst P.projection y =
      pullback.fst P.projection y ≫ a.iso.hom :=
    a.cartesian_hom_fst y P.section_eq P.section_eq
  rw [← Category.assoc, he, Category.assoc, ha]

include ha in
/-- Pullback preserves the original contraction equation on every test. -/
theorem actualUniversalExpansion_kernel_baseChange {T : Scheme.{0}} (y : T ⟶ S) :
    ((cartesianStableFamilyFunctor y).map a).iso.hom ≫
      actualUniversalExpansionBaseChange F s hs y =
        actualUniversalExpansionBaseChange F s hs y := by
  apply pullback.hom_ext
  · rw [Category.assoc, actualUniversalExpansionBaseChange, pullback.lift_fst]
    exact over_original F s a ha y
  · rw [Category.assoc, actualUniversalExpansionBaseChange, pullback.lift_snd]
    exact ((cartesianStableFamilyFunctor y).map a).hom_over

private abbrev test {B : Type} [CommRing B] (x : B) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x})))

include ha in
/-- A nonidentity marked automorphism in the kernel gives an automorphism of
the actual expanded Artinian test. It fixes the contraction and reduces to
the identity modulo a single nonzero element killed by the maximal ideal. -/
theorem actualUniversalExpansion_kernel_principalTest (hne : a ≠ 𝟙 _) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsArtinianRing B)
      (y : Spec (CommRingCat.of B) ⟶ S) (x : B),
      x ≠ 0 ∧ x ∈ IsLocalRing.maximalIdeal B ∧
      (∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0) ∧
      x ^ 2 = 0 ∧
      let b := (cartesianStableFamilyFunctor y).map a
      b ≠ 𝟙 _ ∧ b.iso.hom ≫ actualUniversalExpansionBaseChange F s hs y =
        actualUniversalExpansionBaseChange F s hs y ∧
      (cartesianStableFamilyFunctor (test x)).map b = 𝟙 _ := by
  obtain ⟨B, _, _, _, y, x, hx, hm, hk, hn, hr⟩ :=
    actualStableMarked_exists_principalArtinTest a
      (fun _ _ _ v => actualUniversalExpansion_field_rigid F s v _
        (over_original F s a ha v)) hne
  exact ⟨B, inferInstance, inferInstance, inferInstance, y, x, hx, hm, hk,
    (pow_two x).trans (hk x hm), hn, actualUniversalExpansion_kernel_baseChange F s hs a ha y, hr⟩

end WP.AlgebraicGeometry.MarkedCurves
