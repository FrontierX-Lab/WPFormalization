import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Cartesian comparison of the original contraction and its actual coefficient fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {E X Y S : Scheme.{0}} (c : E ⟶ X) (f : X ⟶ Y) (t : S ⟶ Y)

private theorem hContraction :
    pullback.snd (c ≫ f) t ≫ t = (pullback.fst (c ≫ f) t ≫ c) ≫ f := by
  rw [Category.assoc, pullback.condition]

/-- The map between the actual coefficient fibres of the original contraction. -/
def actualContractionBaseChange : pullback (c ≫ f) t ⟶ pullback f t :=
  (IsPullback.of_hasPullback f t).flip.lift (pullback.snd (c ≫ f) t)
    (pullback.fst (c ≫ f) t ≫ c) (hContraction c f t)

@[reassoc (attr := simp)]
theorem actualContractionBaseChange_fst :
    actualContractionBaseChange c f t ≫ pullback.fst f t = pullback.fst (c ≫ f) t ≫ c :=
  (IsPullback.of_hasPullback f t).flip.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem actualContractionBaseChange_snd :
    actualContractionBaseChange c f t ≫ pullback.snd f t = pullback.snd (c ≫ f) t :=
  (IsPullback.of_hasPullback f t).flip.lift_fst _ _ _

/-- The original contraction and its actual coefficient change form a Cartesian square. -/
theorem actualContractionBaseChange_isPullback :
    IsPullback (pullback.fst (c ≫ f) t) (actualContractionBaseChange c f t) c (pullback.fst f t) :=
  (((IsPullback.of_hasPullback (c ≫ f) t).flip).of_right' (IsPullback.of_hasPullback f t).flip).flip

/-- An original contraction chart induces an actual chart after coefficient change. -/
theorem actualContractionBaseChange_chart_isPullback
    {A Q A' Q' : Scheme.{0}} {a : A ⟶ X} {k : Q ⟶ A} {j : Q ⟶ E}
    {g : A' ⟶ A} {b : Q' ⟶ Q} {k' : Q' ⟶ A'} {a' : A' ⟶ pullback f t}
    (H : IsPullback j k c a) (H' : IsPullback b k' k g)
    (hGround : g ≫ a = a' ≫ pullback.fst f t) :
    ∃ j' : Q' ⟶ pullback (c ≫ f) t, IsPullback j' k' (actualContractionBaseChange c f t) a' := by
  have Htotal := H'.paste_horiz H
  rw [hGround] at Htotal
  exact ⟨_, Htotal.of_right' (actualContractionBaseChange_isPullback c f t)⟩

end WP.AlgebraicGeometry.MarkedCurves
