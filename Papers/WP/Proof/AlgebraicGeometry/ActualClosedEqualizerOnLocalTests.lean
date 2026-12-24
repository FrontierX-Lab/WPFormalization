import Papers.WP.Proof.AlgebraicGeometry.ActualStableDiagonalSpan

/-! Detection of a closed equalizer by locally Noetherian tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T Y B : Scheme.{0}}

/-- An equalizer of relative points in a separated target is closed.
Tests can be restricted to locally Noetherian schemes when the parameter
schemes themselves are locally Noetherian. -/
theorem actualClosedEqualizer_of_localTests [IsLocallyNoetherian B] [IsLocallyNoetherian T]
    (q : Y ⟶ S) [IsSeparated q] (j : B ⟶ T) (x y : T ⟶ Y)
    (h : x ≫ q = y ≫ q) (hj : j ≫ x = j ≫ y)
    (hp : ∀ {A : Scheme.{0}} [IsLocallyNoetherian A] (u : A ⟶ T),
      u ≫ x = u ≫ y → ∃! k : A ⟶ B, k ≫ j = u) : IsClosedImmersion j := by
  let P := Over.mk (x ≫ q)
  let Q := Over.mk q
  let f : P ⟶ Q := Over.homMk x rfl
  let g : P ⟶ Q := Over.homMk y h.symm
  let _ : IsSeparated Q.hom := inferInstanceAs (IsSeparated q)
  let E := equalizer f g
  let t := equalizer.ι f g
  let _ : IsClosedImmersion t.left := inferInstanceAs (IsClosedImmersion (equalizer.ι f g).left)
  let _ : IsLocallyNoetherian P.left := inferInstanceAs (IsLocallyNoetherian T)
  let _ : IsLocallyNoetherian E.left := LocallyOfFiniteType.isLocallyNoetherian t.left
  have ht : t.left ≫ x = t.left ≫ y :=
    congrArg (fun l : E ⟶ Q => l.left) (equalizer.condition f g)
  let J : Over.mk (j ≫ P.hom) ⟶ P := Over.homMk j rfl
  have hj' : J ≫ f = J ≫ g := Over.OverMorphism.ext hj
  let v := equalizer.lift J hj'
  have hv : v.left ≫ t.left = j :=
    congrArg (fun l : Over.mk (j ≫ P.hom) ⟶ P => l.left) (equalizer.lift_ι J hj')
  obtain ⟨r, hr, _⟩ := hp t.left ht
  have h₁ : v.left ≫ r = 𝟙 B := by
    apply (hp j hj).unique _ (Category.id_comp _)
    rw [Category.assoc, hr, hv]
  have h₂ : r ≫ v.left = 𝟙 E.left := by
    apply (cancel_mono t.left).mp
    rw [Category.assoc, hv, hr, Category.id_comp]
  let i : B ≅ E.left := ⟨v.left, r, h₁, h₂⟩
  have he : j = i.hom ≫ t.left := hv.symm
  let z : E.left ⟶ T := t.left
  let _ : IsIso (show B ⟶ E.left from i.hom) := ⟨⟨r, h₁, h₂⟩⟩
  rw [he]
  exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion i.hom z).mpr
    (inferInstanceAs (IsClosedImmersion t.left))

end WP.AlgebraicGeometry.MarkedCurves
