import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicAcyclicStrips

/-! Vanishing of native first cohomology for a pair of open charts over an affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {R M : Type} [CommRing R] [CommRing M]

/-- The overlap of inverse images from opposite factors in a fibre product. -/
theorem product_overlap {L B C : Scheme.{0}} (r : X ⟶ L) (s : Y ⟶ L)
    (m : B ⟶ X) (n : C ⟶ Y) (f : D ⟶ C) (g : D ⟶ B)
    (H : IsPullback f g (n ≫ s) (m ≫ r)) :
    ∃ (a : D ⟶ pullback (pullback.snd r s) n) (b : D ⟶ pullback (pullback.fst r s) m),
      IsPullback a b (pullback.fst (pullback.snd r s) n) (pullback.fst (pullback.fst r s) m) ∧
      a ≫ pullback.snd (pullback.snd r s) n = f ∧ b ≫ pullback.snd (pullback.fst r s) m = g := by
  let u := pullback.fst r s
  let v := pullback.snd r s
  let h : (g ≫ m) ≫ r = (f ≫ n) ≫ s := by rw [Category.assoc, Category.assoc, H.w]
  let c := pullback.lift (g ≫ m) (f ≫ n) h
  let a := pullback.lift c f (pullback.lift_snd _ _ h : c ≫ v = f ≫ n)
  let b := pullback.lift c g (pullback.lift_fst _ _ h : c ≫ u = g ≫ m)
  have ha : a ≫ pullback.snd v n = f := pullback.lift_snd _ _ _
  have hb : b ≫ pullback.snd u m = g := pullback.lift_snd _ _ _
  refine ⟨a, b, ?_, ha, hb⟩
  have he : a ≫ pullback.fst v n = b ≫ pullback.fst u m :=
    (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  have ht := (IsPullback.of_hasPullback u m).paste_horiz (IsPullback.of_hasPullback r s).flip
  have hw : (a ≫ pullback.snd v n) ≫ n = b ≫ pullback.fst u m ≫ v := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, he, Category.assoc]
  have H' : IsPullback (a ≫ pullback.snd v n) (b ≫ pullback.snd u m) (n ≫ s) (m ≫ r) := by
    rw [ha, hb]
    exact H
  exact (H'.of_bot hw ht).of_right he (IsPullback.of_hasPullback v n).flip

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
