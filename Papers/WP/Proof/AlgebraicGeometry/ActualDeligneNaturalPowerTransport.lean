import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerIndexed

/-! A basis of logarithmic sections over the whole family groupoid transports functorially. -/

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

theorem direct_square (a : F ≅ G) (t : Spec (CommRingCat.of T) ⟶ S)
    (v : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) :
    changedIso a (v ≫ t) ≪≫ direct G t v =
      direct F t v ≪≫ changedIso (changedIso a t) v :=
  Iso.ext ((cartesianStableFamilyComposition t v).inv.naturality a.hom)

namespace PowerFrame

variable (b : PowerFrame F d r) (a : F ≅ G)

theorem basis_val (p : Spec (CommRingCat.of T) ⟶ S) (i : Fin r) :
    (b.basis p).val i = b.val p i := rfl

def mapped {T : Type} [CommRing T] (p : Spec (CommRingCat.of T) ⟶ S) :
    SectionBasis (cartesianStableFamily G p) d r :=
  (b.basis p).move (changedIso a p)

theorem mapped_val (p : Spec (CommRingCat.of T) ⟶ S) (i : Fin r) :
    (b.mapped a p).val i = forward (changedIso a p) (b.val p i) := by
  unfold mapped
  rw [SectionBasis.move_val, basis_val]

theorem mapped_natural {T D : Type} [CommRing T] [CommRing D]
    (t : Spec (CommRingCat.of T) ⟶ S)
    (v : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) (i : Fin r) :
    pull (cartesianStableFamily G t) v ((b.mapped a t).val i) =
      forward (direct G t v) ((b.mapped a (v ≫ t)).val i) := by
  rw [mapped_val, mapped_val, pull_marked, b.natural, forward_trans, forward_trans, direct_square]

def move : PowerFrame G d r :=
  ofBases (d := d) (r := r) G (@mapped S g n d r F G b a)
    (@mapped_natural S g n d r F G b a)

end PowerFrame

end WP.AlgebraicGeometry.MarkedCurves.Deligne
