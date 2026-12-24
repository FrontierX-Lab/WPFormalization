import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalTestChange

/-! Transport across an isomorphism preserves a specialized basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D] {g n d : ℕ}

variable {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {r : ℕ} (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

theorem SectionBasis.from_witness {s : ℕ} (x : SectionBasis F d s) (y : SectionBasis F d r)
    (z : SectionBasis (cartesianStableFamily F t) d r)
    (he : ∀ j, pull F t (y.val j) = z.val j) :
    GivesBasis (cartesianStableFamily F t) d (fun i => pull F t (x.val i)) := by
  apply SectionBasis.transfer x y t
  rw [show (fun i => pull F t (y.val i)) = z.val from funext he]
  exact SectionBasis.column_basis z

end WP.AlgebraicGeometry.MarkedCurves.Deligne
