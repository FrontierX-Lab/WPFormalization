import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFamilyTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTransportJet

/-! The actual affine pullback on all prescribed added columns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (x : Chart F h) (y : Chart (cartesianStableFamily F t) (stableOver F t h))

open ArbitraryLogarithmic

local notation "a₀" => alongBase h t
local notation "v₀" => Transport.target a₀ x y

theorem pull_columns (d : ℕ) :
    letI := x.algebra
    letI := (v₀).algebra
    Transfers x.t (v₀).t ((a₀).u x y) ((a₀).w x y) d (actualStablePowerPiece F d)
      (pull F t) (x.readJet d) ((v₀).readJet d) :=
  (a₀).columns x y d

theorem pull_jet {d r : ℕ} {s : SectionBasis (old F h) d r}
    (z : x.Extension s) (i : Fin d) :
    letI := (v₀).algebra
    (v₀).readJet d (pull F t (z.frame.val (Fin.natAdd r i))) =
      Jets.mk (R := T) (v₀).t d
        (((a₀).w x y : (v₀).coefficientRing) ^ d * ((v₀).t * (a₀).u x y) ^ i.val) :=
  pull_columns h t x y d i _ (z.frame.mem (Fin.natAdd r i)) (z.jet_val i)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
