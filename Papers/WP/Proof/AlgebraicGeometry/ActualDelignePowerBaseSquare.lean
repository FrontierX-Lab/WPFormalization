import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerFrameTransport
import Papers.WP.Proof.AlgebraicGeometry.StableCartesianCoherentPasting

/-! Transporting a power along two consecutive changes of ground. -/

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

abbrev liftIso (F : StableMarkedCurveFamily S g n)
    (f : W ⟶ S) (v : Spec (CommRingCat.of T) ⟶ W) :
    cartesianStableFamily F (v ≫ f) ≅ cartesianStableFamily (cartesianStableFamily F f) v :=
  ((cartesianStableFamilyComposition f v).app F).symm

theorem liftIso_square (F : StableMarkedCurveFamily S g n)
    (f : W ⟶ S) (v : Spec (CommRingCat.of T) ⟶ W)
    (w : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) :
    liftIso F f (w ≫ v) ≪≫ direct (cartesianStableFamily F f) v w =
      eqToIso (congrArg (cartesianStableFamily F) (Category.assoc w v f)) ≪≫
        direct F (v ≫ f) w ≪≫ changedIso (liftIso F f v) w := by
  apply Iso.ext_inv
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc]
  exact cartesianStableFamily_composition_associative F f v w

theorem PowerFrame.reindex (b : PowerFrame F d r)
    (v u : Spec (CommRingCat.of T) ⟶ S) (e : v = u) (i : Fin r) :
    forward (eqToIso (congrArg (cartesianStableFamily F) e)) (b.val v i) = b.val u i := by
  subst u
  simp only [eqToIso_refl, forward_id, RingHom.id_apply]

end WP.AlgebraicGeometry.MarkedCurves.Deligne
