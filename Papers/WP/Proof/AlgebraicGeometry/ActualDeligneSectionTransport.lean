import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogPowerBasis

/-! Affine tests commute with the transport of every power column. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}


variable {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

theorem pull_scalar (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (x : R) :
    pull F q (algebraMap R (ringOf F) x) =
      algebraMap T (ringOf (cartesianStableFamily F q)) ((Spec.preimage q).hom x) := by
  suffices ∀ (k : R →+* T), q = Spec.map (CommRingCat.ofHom k) →
      pull F q (algebraMap R (ringOf F) x) =
        algebraMap T (ringOf (cartesianStableFamily F q)) (k x) from
    this (Spec.preimage q).hom (Spec.map_preimage q).symm
  intro k hk
  subst q
  exact pull_algebraMap F k x

abbrev direct (F : StableMarkedCurveFamily S g n)
    (t : Spec (CommRingCat.of T) ⟶ S)
    (v : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) :
    cartesianStableFamily F (v ≫ t) ≅ cartesianStableFamily (cartesianStableFamily F t) v :=
  ((cartesianStableFamilyComposition t v).app F).symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne
