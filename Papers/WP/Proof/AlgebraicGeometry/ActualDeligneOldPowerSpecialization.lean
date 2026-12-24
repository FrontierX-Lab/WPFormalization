import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalFrameSpecialize
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshBaseJet
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshOverlapAdapted

/-! Specialize the older basis with the retained family written explicitly. -/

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

variable [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n)

local notation "G" => cartesianStableFamily F t
local notation "k" => stableOver F t h

def previousBasis {d r : ℕ} (hd : 2 ≤ d) (u : SectionBasis (old F h) d r) :
    SectionBasis (old G k) d r :=
  SectionBasis.specialize (F := old F h) t hr hd u

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
