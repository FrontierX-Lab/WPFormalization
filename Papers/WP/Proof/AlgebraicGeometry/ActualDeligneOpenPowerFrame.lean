import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAffineFrameConstruction

/-! Construction of functorial determinant frames on a principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

variable {U : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {s : R} {u : Fin r → ringOf U}

theorem LocalBasis.valid_columns (h : LocalBasis U d s u)
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hp : IsUnit ((Spec.preimage p).hom s))
    (V : Fin r → ringOf (cartesianStableFamily U p))
    (he : ∀ i, V i = pull U p (u i))
    {D : Type} [CommRing D] (v : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) :
    GivesBasis (cartesianStableFamily (cartesianStableFamily U p) v) d
      (fun i => pull (cartesianStableFamily U p) v (V i)) := by
  simp only [he]
  exact h.frame p hp v

def LocalBasis.frameOn (h : LocalBasis U d s u)
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hp : IsUnit ((Spec.preimage p).hom s)) :
    PowerFrame (cartesianStableFamily U p) d r :=
  frameOfPulls (cartesianStableFamily U p) d (baseColumns U u p)
    (@LocalBasis.valid_columns R T _ _ g n d r U s u h p hp
      (baseColumns U u p) (baseColumns_val U u p))

end WP.AlgebraicGeometry.MarkedCurves.Deligne
