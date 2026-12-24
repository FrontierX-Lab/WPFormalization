import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionArtinRigidity

/-! The expansion contraction detects all marked isomorphisms into every
locally Noetherian pullback, including nonseparated and nonreduced tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)

private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev u := (E F s).prestable.projection
private abbrev c := actualUniversalExpansionToOriginal F s
private abbrev G {T : Scheme.{0}} (y : T ⟶ S) := cartesianStableFamily (E F s) y
private abbrev r {T : Scheme.{0}} (y : T ⟶ S) := pullback.fst (u F s) y
private abbrev C {T : Scheme.{0}} (y : T ⟶ S) := actualUniversalExpansionBaseChange F s hs y

variable {T : Scheme.{0}} (y : T ⟶ S) (a : G F s y ⟶ G F s y)
    (ha : a.iso.hom ≫ r F s y ≫ c F s = r F s y ≫ c F s)

private abbrev i {R : Scheme.{0}} (v : R ⟶ T) :=
  (cartesianStableFamilyComposition y v).app (E F s)

private abbrev test {R : Scheme.{0}} (v : R ⟶ T) : G F s (v ≫ y) ⟶ G F s (v ≫ y) :=
  (i F s y v).inv ≫ (cartesianStableFamilyFunctor v).map a ≫ (i F s y v).hom

include ha in
private theorem test_contracts {R : Scheme.{0}} (v : R ⟶ T) :
    (test F s y a v).iso.hom ≫ r F s (v ≫ y) ≫ c F s = r F s (v ≫ y) ≫ c F s := by
  let q := (G F s y).prestable.projection
  let b := (cartesianStableFamilyFunctor v).map a
  let e := iteratedPullbackIso (u F s) y v
  have h : b.iso.hom ≫ pullback.fst q v = pullback.fst q v ≫ a.iso.hom :=
    a.cartesian_hom_fst v (G F s y).prestable.section_eq (G F s y).prestable.section_eq
  have he : e.hom ≫ r F s (v ≫ y) = pullback.fst q v ≫ r F s y :=
    iteratedPullbackIso_fst (u F s) y v
  have hb : b.iso.hom ≫ e.hom ≫ r F s (v ≫ y) ≫ c F s =
      e.hom ≫ r F s (v ≫ y) ≫ c F s := by
    rw [← Category.assoc e.hom, he, Category.assoc, ← Category.assoc b.iso.hom,
      h, Category.assoc, ha]
  change (e.inv ≫ b.iso.hom ≫ e.hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, hb, Iso.inv_hom_id_assoc]

private theorem test_id {R : Scheme.{0}} (v : R ⟶ T) (h : test F s y a v = 𝟙 _) :
    (cartesianStableFamilyFunctor v).map a = 𝟙 _ := by
  apply (cancel_mono (i F s y v).hom).mp
  apply (cancel_epi (i F s y v).inv).mp
  rw [Category.id_comp, Iso.inv_hom_id]
  exact h

include ha in
private theorem test_baseChange {R : Scheme.{0}} (v : R ⟶ T) :
    (test F s y a v).iso.hom ≫ C F s hs (v ≫ y) = C F s hs (v ≫ y) := by
  apply pullback.hom_ext
  · rw [Category.assoc, C, actualUniversalExpansionBaseChange, pullback.lift_fst]
    exact test_contracts F s y a ha v
  · rw [Category.assoc, C, actualUniversalExpansionBaseChange, pullback.lift_snd]
    exact (test F s y a v).hom_over

private theorem conjugated_eq {C D : Type*} [Category C] [Category D] {X Y : C}
    (j : X ≅ Y) (b : X ⟶ X) (Λ : C ⥤ D) (h : Λ.map b = 𝟙 _) :
    Λ.map (j.inv ≫ b ≫ j.hom) = 𝟙 _ := by
  rw [Λ.map_comp, Λ.map_comp, h, Category.id_comp, ← Λ.map_comp, Iso.inv_hom_id, Λ.map_id]

variable [IsLocallyNoetherian T]

include hs ha in
/-- A marked vertical automorphism over the original contraction is trivial
after any locally Noetherian change of base. -/
theorem actualUniversalExpansion_pulled_rigid : a = 𝟙 _ := by
  by_contra hne
  have hf (K : Type) [Field K] [IsAlgClosed K] (v : Spec (CommRingCat.of K) ⟶ T) :
      (cartesianStableFamilyFunctor v).map a = 𝟙 _ :=
    test_id F s y a v (actualUniversalExpansion_field_rigid F s (v ≫ y) _
      (test_contracts F s y a ha v))
  obtain ⟨B, _, _, _, v, x, hx, hm, hk, hn, hr⟩ :=
    actualStableMarked_exists_principalArtinTest a hf hne
  let R := Spec (CommRingCat.of B)
  let z := IsLocalRing.closedPoint B
  let k := R.residueField z
  let K := AlgebraicClosure k
  let w : Spec (CommRingCat.of K) ⟶ R := Spec.algebraMap k K ≫ R.fromSpecResidueField z
  apply hn
  apply test_id F s y a v
  apply actualUniversalExpansion_artin_small_rigid F s hs x hx hm hk (v ≫ y) w _
    (test_baseChange F s hs y a ha v)
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x})))
  let Λ := cartesianStableFamilyFunctor (g := g) (n := 1) f
  change Λ.map (test F s y a v) = _
  have e : Λ.map ((cartesianStableFamilyFunctor v).map a) = 𝟙 _ := hr
  exact conjugated_eq (i F s y v) _ Λ e

include hs in
/-- Composing with the map from any pulled expansion to the original curve
detects equality even for arrows with a different source. -/
theorem actualUniversalExpansion_pulled_eq_of_contraction {H : StableMarkedCurveFamily T g 1}
    (a b : H ⟶ G F s y)
    (h : a.iso.hom ≫ r F s y ≫ c F s = b.iso.hom ≫ r F s y ≫ c F s) : a = b := by
  have he : a.symm.trans b = (𝟙 (G F s y) : G F s y ⟶ G F s y) := by
    apply actualUniversalExpansion_pulled_rigid F s hs y
    change (a.iso.inv ≫ b.iso.hom) ≫ _ = _
    rw [Category.assoc, ← h, Iso.inv_hom_id_assoc]
  have ee : a.iso.inv ≫ b.iso.hom = 𝟙 _ :=
    congrArg (fun f : G F s y ⟶ G F s y => f.iso.hom) he
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  rw [← Iso.hom_inv_id_assoc a.iso b.iso.hom, ee, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves
