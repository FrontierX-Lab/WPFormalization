import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshBaseRingNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOldPowerSpecialization

/-! Identify the old columns over the test family. -/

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

theorem previousBasis_val {d r : ℕ} (hd : 2 ≤ d) (u : SectionBasis (old F h) d r)
    (j : Fin r) : (previousBasis h t hr hd u).val j = pullOld h t (u.val j) :=
  SectionBasis.specialize_val (F := old F h) t hr hd u j

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
