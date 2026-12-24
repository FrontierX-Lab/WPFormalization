import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelationLimit

/-! The finite relation diagram on schemes, with a criterion for a split stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.FiniteRelations

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

variable (f : A →ₐ[R] B)

abbrev schemes : (Index f)ᵒᵖ ⥤ Scheme.{0} := (diagram f).op ⋙ Scheme.Spec

abbrev schemeCone : Cone (schemes f) := Scheme.Spec.mapCone (cocone f).op

def schemeLimit (hf : Function.Surjective f) : IsLimit (schemeCone f) :=
  isLimitOfPreserves Scheme.Spec (coconeIsColimit f hf).op

theorem schemeAffine (i : (Index f)ᵒᵖ) : IsAffine ((schemes f).obj i) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (Stage f i.unop))))

theorem schemeAffineMap {i j : (Index f)ᵒᵖ} (u : i ⟶ j) :
    IsAffineHom ((schemes f).map u) :=
  inferInstanceAs (IsAffineHom (Spec.map ((diagram f).map u.unop)))

def schemeBase : schemes f ⟶ (Functor.const _).obj (Spec (CommRingCat.of R)) where
  app i := Spec.algebraMap R (Stage f i.unop)
  naturality := by
    intro i j u
    change Spec.map (CommRingCat.ofHom (changeStage f u.unop)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Stage f j.unop))) =
        Spec.algebraMap R (Stage f i.unop) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    rfl

theorem schemeCone_base (i : (Index f)ᵒᵖ) :
    (schemeCone f).π.app i ≫ (schemeBase f).app i = Spec.algebraMap R B := by
  change Spec.map (CommRingCat.ofHom (evaluation f i.unop).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Stage f i.unop))) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (evaluation f i.unop).commutes

private theorem split_of_scheme_section (g : A →ₐ[R] B)
    (s : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B))
    (h : s ≫ Spec.algebraMap R B = Spec.algebraMap R A)
    (hs : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ s = 𝟙 _) :
    ∃ u : B →ₐ[R] A, ∀ y, g (u y) = y := by
  let m := Spec.preimage s
  have e : CommRingCat.ofHom (algebraMap R B) ≫ m = CommRingCat.ofHom (algebraMap R A) := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map m = s from Spec.map_preimage _]
    exact h
  have k : m ≫ CommRingCat.ofHom g.toRingHom = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map m = s from Spec.map_preimage _, Spec.map_id, hs]
  let u : B →ₐ[R] A := { m.hom with commutes' := fun x => ConcreteCategory.congr_hom e x }
  exact ⟨u, fun y => ConcreteCategory.congr_hom k y⟩

/-- A stage splitting the affine limit projection forces finite presentation. -/
theorem finitePresentation_of_scheme_stage [Algebra.FinitePresentation R A]
    (i : (Index f)ᵒᵖ) (s : (schemes f).obj i ⟶ (schemeCone f).pt)
    (h : s ≫ Spec.algebraMap R B = (schemeBase f).app i)
    (hs : (schemeCone f).π.app i ≫ s = 𝟙 _) : Algebra.FinitePresentation R B := by
  obtain ⟨u, hu⟩ := split_of_scheme_section (evaluation f i.unop) s h hs
  have : Algebra.FinitePresentation R (Stage f i.unop) := stage_presentation f i.unop
  exact finitePresentation_of_split (evaluation f i.unop) u hu

end WP.AlgebraicGeometry.FiniteRelations
