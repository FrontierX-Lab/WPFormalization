import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalTestChangeIso

/-! A frame specializes along all affine arrows into its base. -/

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

theorem PowerFrame.transfer {Y : Scheme.{0}} {G : StableMarkedCurveFamily Y g n}
    (u : PowerFrame G d r) (p : Spec (CommRingCat.of R) ⟶ Y)
    (e : cartesianStableFamily G p ≅ F) {s : ℕ} (x : SectionBasis F d s) :
    GivesBasis (cartesianStableFamily F t) d (fun i => pull F t (x.val i)) := by
  let m := direct G p t ≪≫ changedIso e t
  refine SectionBasis.from_witness t x ((u.basis p).move e)
    ((u.basis (t ≫ p)).move m) ?_
  intro i
  rw [SectionBasis.move_val, pull_marked, SectionBasis.move_val, ← PowerFrame.basis_transport,
    forward_trans]

end WP.AlgebraicGeometry.MarkedCurves.Deligne
