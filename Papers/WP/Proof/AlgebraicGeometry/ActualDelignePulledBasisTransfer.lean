import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneBasisTransferScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePrincipalPowerFrame

/-! If one basis survives scalar extension, every basis does. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T : Type} [CommRing R] [CommRing T] {r s : ℕ}

open ArbitraryLogarithmic
variable {g n d : ℕ} {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

theorem SectionBasis.transferVia {G : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}
    (x : SectionBasis F d r) (y : SectionBasis F d s)
    (a : R →+* T) (p : ringOf F →+* ringOf G)
    (hp : ∀ c, p (algebraMap R (ringOf F) c) = algebraMap T (ringOf G) (a c))
    (v : GivesBasis G d (fun i => p (y.val i))) :
    GivesBasis G d (fun i => p (x.val i)) :=
  survives (R := R) (T := T) (A := ringOf F) (B := ringOf G)
    x.val y.val x.independent (x.span.trans y.span.symm)
    a p hp (actualStablePowerPiece G d) v

theorem SectionBasis.transfer (x : SectionBasis F d r) (y : SectionBasis F d s)
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (v : GivesBasis (cartesianStableFamily F t) d (fun i => pull F t (y.val i))) :
    GivesBasis (cartesianStableFamily F t) d (fun i => pull F t (x.val i)) :=
  SectionBasis.transferVia (G := cartesianStableFamily F t) x y (Spec.preimage t).hom
    (pull F t) (pull_scalar F t) v

end WP.AlgebraicGeometry.MarkedCurves.Deligne
