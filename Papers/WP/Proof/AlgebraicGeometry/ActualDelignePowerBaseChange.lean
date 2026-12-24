import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerBaseSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNaturalPowerTransport

/-! Arbitrary base changes of relative power frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}


variable {F G H : StableMarkedCurveFamily S g n}

namespace PowerFrame

variable (b : PowerFrame F d r) (f : W ⟶ S)

def moved {T : Type} [CommRing T] (v : Spec (CommRingCat.of T) ⟶ W) :
    SectionBasis (cartesianStableFamily (cartesianStableFamily F f) v) d r :=
  (b.basis (v ≫ f)).move (liftIso F f v)

theorem moved_val (v : Spec (CommRingCat.of T) ⟶ W) (i : Fin r) :
    (b.moved f v).val i = forward (liftIso F f v) (b.val (v ≫ f) i) := by
  unfold moved
  rw [SectionBasis.move_val, basis_val]

theorem moved_natural {T D : Type} [CommRing T] [CommRing D]
    (v : Spec (CommRingCat.of T) ⟶ W)
    (w : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) (i : Fin r) :
    pull (cartesianStableFamily (cartesianStableFamily F f) v) w ((b.moved f v).val i) =
      forward (direct (cartesianStableFamily F f) v w) ((b.moved f (w ≫ v)).val i) := by
  rw [moved_val, moved_val, pull_marked, b.natural, forward_trans, forward_trans,
    liftIso_square]
  rw [← b.reindex _ _ (Category.assoc w v f) i, forward_trans]

def baseChange : PowerFrame (cartesianStableFamily F f) d r :=
  ofBases (d := d) (r := r) (cartesianStableFamily F f)
    (@moved S W g n d r F b f) (@moved_natural S W g n d r F b f)

end PowerFrame

end WP.AlgebraicGeometry.MarkedCurves.Deligne
