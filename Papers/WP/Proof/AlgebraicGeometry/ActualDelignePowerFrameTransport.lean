import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAffineFrameConstruction

/-! Functorial bases transport along isomorphisms of the original family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

theorem forward_trans {A B C : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (a : A ≅ B) (b : B ≅ C) (x : ringOf A) :
    forward b (forward a x) = forward (a ≪≫ b) x := by
  have h := RingHom.congr_fun (forward_comp a b) x
  rw [RingHom.comp_apply] at h
  exact h

theorem pull_marked {A B : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (a : A ≅ B) (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (x : ringOf A) :
    pull B v (forward a x) = forward (changedIso a v) (pull A v x) := by
  have h : (pull B v).comp (forward a) = (forward (changedIso a v)).comp (pull A v) :=
    by
      unfold changedIso
      exact pull_forward A v a
  have he := RingHom.congr_fun h x
  rw [RingHom.comp_apply, RingHom.comp_apply] at he
  exact he


end WP.AlgebraicGeometry.MarkedCurves.Deligne
