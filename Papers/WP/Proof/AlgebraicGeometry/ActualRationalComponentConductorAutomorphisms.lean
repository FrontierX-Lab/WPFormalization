import Papers.WP.Proof.AlgebraicGeometry.ActualRationalNormalizedComponentSpecialPointBound

/-! An automorphism fixing the genuine normalized conductor branch
points on one rational component extends across the original conductor
pushout by the identity on all other components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {ι : Type} (C : ι → Scheme.{0})

private abbrev FieldPoint (X : Scheme.{0}) := Spec (CommRingCat.of K) ⟶ X

/-- Every actual field point of a scheme coproduct factors through its
one original open summand. -/
theorem actualFieldPoint_factors_schemeCoproduct (r : FieldPoint (K := K) (∐ C)) :
    ∃ (j : ι) (s : FieldPoint (K := K) (C j)), s ≫ Sigma.ι C j = r := by
  let x := IsLocalRing.closedPoint K
  have : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  obtain ⟨j, y, hy⟩ := (sigmaOpenCover C).exists_eq (r x)
  have hj : Set.range r ⊆ Set.range (Sigma.ι C j) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨y, hy.trans (congrArg r (Subsingleton.elim x p))⟩
  exact ⟨j, IsOpenImmersion.lift (Sigma.ι C j) r hj, IsOpenImmersion.lift_fac _ _ _⟩

variable (j : ι) (E : projectiveLine K ≅ C j)

private def componentExtension (e : projectiveLine K ≅ projectiveLine K) : (∐ C) ≅ (∐ C) := by
  classical
  exact Sigma.mapIso fun m ↦ if hm : m = j then
    eqToIso (congrArg C hm) ≪≫ E.symm ≪≫ e ≪≫ E ≪≫ (eqToIso (congrArg C hm)).symm
  else Iso.refl _

private theorem componentExtension_other (e : projectiveLine K ≅ projectiveLine K)
    {m : ι} (hm : m ≠ j) :
    Sigma.ι C m ≫ (componentExtension C j E e).hom = Sigma.ι C m := by
  classical
  simp [componentExtension, hm]

private theorem componentExtension_own (e : projectiveLine K ≅ projectiveLine K) :
    E.hom ≫ Sigma.ι C j ≫ (componentExtension C j E e).hom =
      e.hom ≫ E.hom ≫ Sigma.ι C j := by
  classical
  simp [componentExtension]

private abbrev embeddedPoint (v : FieldPoint (K := K) (projectiveLine K)) :
    FieldPoint (K := K) (∐ C) := v ≫ E.hom ≫ Sigma.ι C j

private theorem componentExtension_fixes (e : projectiveLine K ≅ projectiveLine K)
    (r : FieldPoint (K := K) (∐ C))
    (h : ∀ v : FieldPoint (K := K) (projectiveLine K), embeddedPoint C j E v = r → v ≫ e.hom = v) :
    r ≫ (componentExtension C j E e).hom = r := by
  obtain ⟨m, u, hu⟩ := actualFieldPoint_factors_schemeCoproduct C r
  by_cases hm : m = j
  · subst m
    let v := u ≫ E.inv
    have hv : embeddedPoint C j E v = r := by
      change (u ≫ E.inv) ≫ E.hom ≫ Sigma.ι C j = r
      rw [Category.assoc, E.inv_hom_id_assoc, hu]
    rw [← hv]
    change (v ≫ E.hom ≫ Sigma.ι C j) ≫ (componentExtension C j E e).hom = _
    simp only [Category.assoc, componentExtension_own]
    rw [← Category.assoc, h v hv]
  · rw [← hu, Category.assoc, componentExtension_other C j E e hm]

set_option maxHeartbeats 2300000 in
-- Every chosen field point is checked as an original morphism through its actual coproduct summand.
/-- The rational component of an actual normalized coproduct cannot
have all its original conductor branches and marks at two points if
the original conductor square is a pushout and marked automorphisms
of the original curve are finite. -/
theorem finiteMarkedAutomorphisms_preclude_twoPointConductorComponent [Infinite K]
    {W D X : Scheme.{0}} {n : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (s : Fin n → FieldPoint (K := K) X)
    [Finite (MarkedFamilyIso q q s s)]
    (u : W ⟶ ∐ C) (v : W ⟶ D) (f : (∐ C) ⟶ X) (g : D ⟶ X)
    (hP : IsPushout u v f g)
    (hOver : E.hom ≫ Sigma.ι C j ≫ f ≫ q = lineStructureMorphism K)
    (hGeneric : let _ : IsIntegral (projectiveLine K) := projectiveLine_integral K
      IsIso ((E.hom ≫ Sigma.ι C j ≫ f).stalkMap (genericPoint (projectiveLine K))))
    {J : Type} (r : J → FieldPoint (K := K) W) (hR : IsColimit (Cofan.mk W r))
    (t : Fin n → FieldPoint (K := K) (∐ C)) (ht : ∀ m, t m ≫ f = s m)
    (a b : FieldPoint (K := K) (projectiveLine K)) (hab : a ≠ b)
    (ha : a ≫ lineStructureMorphism K = 𝟙 _) (hb : b ≫ lineStructureMorphism K = 𝟙 _)
    (hNode : ∀ (k : J) (p : FieldPoint (K := K) (projectiveLine K)),
      embeddedPoint C j E p = r k ≫ u → p = a ∨ p = b)
    (hMark : ∀ (m : Fin n) (p : FieldPoint (K := K) (projectiveLine K)),
      embeddedPoint C j E p = t m → p = a ∨ p = b) : False := by
  let L := E.hom ≫ Sigma.ι C j ≫ f
  apply finiteMarkedAutomorphisms_preclude_twoPointNormalizedComponent
    K q s L hGeneric a b ha hb hab
  intro e
  let eN := componentExtension C j E e.val
  have hOverN : eN.hom ≫ f ≫ q = f ≫ q := by
    apply Sigma.hom_ext
    intro m
    by_cases hm : m = j
    · subst m
      apply (cancel_epi E.hom).mp
      calc
        _ = (E.hom ≫ Sigma.ι C j ≫ eN.hom) ≫ f ≫ q := by simp only [Category.assoc]
        _ = (e.val.hom ≫ E.hom ≫ Sigma.ι C j) ≫ f ≫ q :=
          congrArg (· ≫ f ≫ q) (componentExtension_own C j E e.val)
        _ = _ := by simp only [Category.assoc, hOver, e.property.1]
    · rw [← Category.assoc, componentExtension_other C j E e.val hm]
  have hgfix : u ≫ eN.hom = u := by
    apply Cofan.IsColimit.hom_ext hR
    intro k
    rw [← Category.assoc]
    apply componentExtension_fixes C j E e.val
    intro p hp
    rcases hNode k p hp with h | h
    · exact h.symm ▸ e.property.2.1
    · exact h.symm ▸ e.property.2.2
  have hmfix (m : Fin n) : t m ≫ eN.hom = t m := by
    apply componentExtension_fixes C j E e.val
    intro p hp
    rcases hMark m p hp with h | h
    · exact h.symm ▸ e.property.2.1
    · exact h.symm ▸ e.property.2.2
  obtain ⟨iso, hi⟩ := exists_markedFamilyAutomorphism_of_componentPushout u v f g hP q s eN
    hOverN hgfix (fun m ↦ Or.inl ⟨t m, ht m, hmfix m⟩)
  refine ⟨iso, ?_⟩
  change (E.hom ≫ Sigma.ι C j ≫ f) ≫ iso.iso.hom = e.val.hom ≫ E.hom ≫ Sigma.ι C j ≫ f
  rw [Category.assoc, Category.assoc, hi]
  simpa only [Category.assoc] using congrArg (· ≫ f) (componentExtension_own C j E e.val)

end WP.AlgebraicGeometry.MarkedCurves
