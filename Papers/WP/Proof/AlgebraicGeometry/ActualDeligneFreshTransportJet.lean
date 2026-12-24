import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCartierTransportFactors
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshRingSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMonomialTransfer

/-! The prescribed columns in any pulled-back and reframed Cartier chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic Coefficients TopologicalSpace

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

namespace Transport

variable {F h G k} (a : Transport F h G k) (x : Chart F h) (y : Chart G k)

local notation "v" => target a x y
local notation "P" => coverOf F
local notation "Q" => coverOf G
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C G)
local notation "D₀" => Chart.coefficientRing v

theorem columns (d : ℕ) :
    letI := x.algebra
    letI := (v).algebra
    Transfers x.t (v).t (a.u x y) (a.w x y) d (actualStablePowerPiece F d)
      (compare F G a.f a.now) (x.readJet d) ((v).readJet d) :=
  transport_columns (X := F.prestable.curve) (Y := G.prestable.curve)
    (M := L F) (N := L G) P A a.f a.now Q B (C F).covers (C G).covers
    x.hj (a.left x y) (v).hj F.prestable.projection G.prestable.projection
    x.t (v).t (a.u x y) (a.parameter x y).choose_spec d

variable {d r : ℕ} {s : SectionBasis (old F h) d r}

theorem jet_on_image (z : x.Extension s) (i : Fin d) :
    letI := (v).algebra
    (v).readJet d (compare F G a.f a.now (z.frame.val (Fin.natAdd r i))) =
      Jets.mk (R := D) (v).t d ((a.w x y : D₀) ^ d * ((v).t * a.u x y) ^ i.val) :=
  a.columns x y d i _ (z.frame.mem (Fin.natAdd r i)) (z.jet_val i)

end Transport

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
