import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerFrameTransport

/-! Making a frame from indexed bases on the category of affine tests. -/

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

def PowerFrame.ofBases (F : StableMarkedCurveFamily S g n)
    (b : ∀ {T : Type} [CommRing T] (q : Spec (CommRingCat.of T) ⟶ S),
      SectionBasis (cartesianStableFamily F q) d r)
    (h : ∀ {T D : Type} [CommRing T] [CommRing D] (q : Spec (CommRingCat.of T) ⟶ S)
      (v : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) (i : Fin r),
      pull (cartesianStableFamily F q) v ((b q).val i) =
        forward (direct F q v) ((b (v ≫ q)).val i)) : PowerFrame F d r where
  val q := (b q).val
  valid q := (b q).column_basis
  natural := @h

end WP.AlgebraicGeometry.MarkedCurves.Deligne
