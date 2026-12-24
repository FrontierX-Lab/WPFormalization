import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenSectionEvaluation

/-! The pullback of a section to the actual finite conductor and its residue at an
original point agree with evaluation at the corresponding point of the parent open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An original rational point factors through an open immersion if its closed point lies in
that open. -/
theorem actualRationalPoint_lift_of_closedPoint_mem_range {K : Type} [Field K]
    {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    (p : Spec (CommRingCat.of K) ⟶ Y) (h : p (IsLocalRing.closedPoint K) ∈ Set.range j) :
    ∃ l : Spec (CommRingCat.of K) ⟶ X, l ≫ j = p := by
  have hRange : Set.range p ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact (Subsingleton.elim x (IsLocalRing.closedPoint K)).symm ▸ h
  exact ⟨IsOpenImmersion.lift j p hRange, IsOpenImmersion.lift_fac j p hRange⟩

variable {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    [Finite ↥X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) (r : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType q] [LocallyOfFiniteType r] (f : X ⟶ Y)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U)

private instance : Finite ↥V.toScheme := Finite.of_injective Subtype.val Subtype.val_injective

omit [IsReduced X] in
/-- The actual rational point at an original conductor point maps to the actual rational point
on the target open if the target open is finite reduced. -/
theorem actualFiniteReducedOpenRationalPoint_comp [Finite ↥Y] (hf : f ≫ r = q)
    (x : V.toScheme) :
    letI : Finite ↥U.toScheme := Finite.of_injective Subtype.val Subtype.val_injective
    finiteReducedScheme_rationalPoint (V.ι ≫ q) x ≫ f.resLE U V h =
      finiteReducedScheme_rationalPoint (U.ι ≫ r) (f.resLE U V h x) := by
  let _ : Finite ↥U.toScheme := Finite.of_injective Subtype.val Subtype.val_injective
  apply AlgebraicGeometry.ext_of_apply_closedPoint_eq (U.ι ≫ r)
  · rw [Category.assoc, ← Category.assoc (f.resLE U V h), Scheme.Hom.resLE_comp_ι,
      Category.assoc V.ι, hf, finiteReducedScheme_rationalPoint_ground]
  · exact finiteReducedScheme_rationalPoint_ground _ _
  · rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply,
      finiteReducedScheme_rationalPoint_apply]

/-- The pullback of any original open section has at each conductor point the actual composed
rational evaluation on the target open. -/
theorem actualFiniteReducedOpenSectionRingProduct_appLE (x : V.toScheme) (a : Γ(Y, U)) :
    actualFiniteReducedOpenSectionRingProduct q V (f.appLE U V h a) x =
      actualRationalOpenSectionEvaluation U
        (finiteReducedScheme_rationalPoint (V.ι ≫ q) x ≫ f.resLE U V h) a := by
  rw [actualFiniteReducedOpenSectionRingProduct_apply]
  exact actualRationalOpenSectionEvaluation_appLE f h _ a

/-- On two reduced finite opens the actual section map is pullback of the rational coordinates. -/
theorem actualFiniteReducedOpenSectionRingProduct_appLE_of_finite [Finite ↥Y] [IsReduced Y]
    (hf : f ≫ r = q) (x : V.toScheme) (a : Γ(Y, U)) :
    actualFiniteReducedOpenSectionRingProduct q V (f.appLE U V h a) x =
      actualFiniteReducedOpenSectionRingProduct r U a (f.resLE U V h x) := by
  rw [actualFiniteReducedOpenSectionRingProduct_appLE q f h,
    actualFiniteReducedOpenSectionRingProduct_apply,
    actualFiniteReducedOpenRationalPoint_comp q r f h hf]

end WP.AlgebraicGeometry.MarkedCurves
