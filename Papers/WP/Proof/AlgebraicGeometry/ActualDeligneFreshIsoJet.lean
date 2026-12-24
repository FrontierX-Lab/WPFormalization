import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFamilyTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTransportJet
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshRingNatural

/-! The action of every actual marked isomorphism on the added monomial columns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (e : F ≅ G)

open ArbitraryLogarithmic

variable (x : Chart F h) (y : Chart G k)

local notation "a₀" => alongIso h k e
local notation "v₀" => Transport.target a₀ x y

theorem forward_columns (d : ℕ) :
    letI := x.algebra
    letI := (v₀).algebra
    Transfers x.t (v₀).t ((a₀).u x y) ((a₀).w x y) d (actualStablePowerPiece F d)
      (forward e) (x.readJet d) ((v₀).readJet d) :=
  (a₀).columns x y d

theorem forward_jet {d r : ℕ} {s : SectionBasis (old F h) d r}
    (z : x.Extension s) (i : Fin d) :
    letI := (v₀).algebra
    (v₀).readJet d (forward e (z.frame.val (Fin.natAdd r i))) =
      Jets.mk (R := R) (v₀).t d
        (((a₀).w x y : (v₀).coefficientRing) ^ d * ((v₀).t * (a₀).u x y) ^ i.val) :=
  forward_columns h k e x y d i _ (z.frame.mem (Fin.natAdd r i)) (z.jet_val i)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
