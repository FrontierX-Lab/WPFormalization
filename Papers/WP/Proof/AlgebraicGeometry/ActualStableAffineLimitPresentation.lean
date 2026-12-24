import Papers.WP.Proof.AlgebraicGeometry.ActualStableAffineLimitObjects

/-! Object descent and the genuine isomorphism colimits for every
cofiltered system of affine complex test schemes in the stable range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] (D : I ⥤ Scheme.{0}) (c : Cone D)
    (i : I) {g n : ℕ}

/-- All refinements of the given affine test, with their structural maps
to that original test scheme. -/
def actualAffineRefinements : Over.forget i ⋙ D ⟶ (Functor.const (Over i)).obj (D.obj i) where
  app j := D.map j.hom
  naturality := by
    intro j k f
    change D.map f.left ≫ D.map k.hom = D.map j.hom ≫ 𝟙 _
    rw [← D.map_comp, Over.w, Category.comp_id]

/-- The actual limit isomorphism cocone of any pair over a common stage. -/
abbrev actualStableRefinementCocone (F G : StableMarkedCurveFamily (D.obj i) g n) :=
  (actualStableMarkedIsomorphismFppfSheaf F G).obj.mapCocone
    (actualTestOverCone (Over.forget i ⋙ D) (actualAffineRefinements D i)
      (c.whisker (Over.forget i)) (c.π.app i) (fun j => c.w j.hom)).op

variable [IsCofiltered I] [∀ i, IsAffine (D.obj i)]
    (t : D ⟶ (Functor.const I).obj (Spec (CommRingCat.of ℂ)))

/-- The comparison is a colimit on the full cofinal category of refinements,
with no injectivity hypothesis on the coefficient-ring homomorphisms. -/
def actualStableRefinement_isColimit (hc : IsLimit c)
    (F G : StableMarkedCurveFamily (D.obj i) g n) (hr : 2 < 2 * g + n)
    (s : D.obj i ⟶ Spec (CommRingCat.of ℂ)) :
    IsColimit (actualStableRefinementCocone D c i F G) := by
  classical
  let A := Over.forget i ⋙ D
  have _ (j : Over i) : IsAffine (A.obj j) := inferInstanceAs (IsAffine (D.obj j.left))
  have _ {j k : Over i} (f : j ⟶ k) : IsAffineHom (A.map f) := by infer_instance
  let h : IsLimit (c.whisker (Over.forget i)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  exact actualStableMarkedIsomorphism_isColimit A (actualAffineRefinements D i)
    (c.whisker (Over.forget i)) (c.π.app i) (fun j => c.w j.hom) h F G s hr

/-- The two limit-preservation conditions of the actual groupoid on a
specified inverse system. -/
structure ActualStableAffineLimitPresentation (g n : ℕ) : Prop where
  objects : ∀ F : StableMarkedCurveFamily c.pt g n,
    ∃ (j : I) (G : StableMarkedCurveFamily (D.obj j) g n),
      Nonempty (F ⟶ cartesianStableFamily G (c.π.app j))
  arrows : ∀ (j : I) (F G : StableMarkedCurveFamily (D.obj j) g n),
    Nonempty (IsColimit (actualStableRefinementCocone D c j F G))

/-- The stable moduli groupoid on arbitrary complex affine test schemes
preserves filtered limits in the sense of object and isomorphism descent. -/
theorem actualStableAffineLimitPresentation (q : c.pt ⟶ Spec (CommRingCat.of ℂ))
    (hq : ∀ j, c.π.app j ≫ t.app j = q) (hc : IsLimit c)
    (hr : 2 < 2 * g + n) (hOpen : ActualGenericStableOpen g n) :
    ActualStableAffineLimitPresentation D c g n where
  objects := (actualStableFinitePresentation hr hOpen).exists_object_at_stage D t c q hq hc
  arrows j F G := ⟨actualStableRefinement_isColimit D c j hc F G hr (t.app j)⟩

end WP.AlgebraicGeometry.MarkedCurves
