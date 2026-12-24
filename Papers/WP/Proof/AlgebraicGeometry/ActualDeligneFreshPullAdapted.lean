import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTransportAdaptedCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePreviousBasisValues
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshBaseJet
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshOverlapAdapted

/-! The specialized columns form an adapted basis over every affine test. -/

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

theorem pull_adapted [Nontrivial T] {d r s : ℕ} (hd : 2 ≤ d)
    {u : SectionBasis (old F h) d r} {w : SectionBasis (old G k) d s}
    (z : x.Extension u) (v : y.Extension w) :
    Jets.Adapted (Iso.refl (old G k)) (Iso.refl G) ((a₀).p x y) ((a₀).q x y)
      (previousBasis h t hr hd u) w (z.frame.specialize t (Nat.lt_succ_of_lt hr) hd) v.frame := by
  refine (a₀).adapted_of_values x y (previousBasis h t hr hd u)
    (z.frame.specialize t (Nat.lt_succ_of_lt hr) hd) v ?_ ?_
  · intro j
    rw [SectionBasis.specialize_val, previousBasis_val, z.old_val]
    exact (extend_pull h t (u.val j)).symm
  · intro j
    rw [SectionBasis.specialize_val]
    exact pull_jet h t x y z j

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
