import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedJetOldImage
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationPullGrade

/-! The jet criterion with no prescribed comparison chart over the new local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ArbitraryLogarithmic WP.Geometry.Prestable

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Chart

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T] {g n : ℕ}
    {F : StableMarkedCurveFamily (pt R) g (n + 1)}
    {k : Fin (n + 1)} (c : Chart F k)

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "G" => cartesianStableFamily F t
local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable F)) t
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase

theorem local_old_image [IsLocalRing R] [Algebra ℂ R] [IsLocalRing T]
    (hi : Function.Injective (algebraMap R T))
    (h : HasFiniteGeometricAutomorphisms (Relative.retained G k))
    (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d)
    (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d) :
    c.readJet d x = 0 ↔ ∃ z ∈ actualStablePowerPiece (Valuation.kept G k h) d,
      Valuation.raiseSection G k h z = pull F t x := by
  obtain ⟨b,hb⟩ := c.after t
  exact c.old_on_test b hb hi h d x hx (Valuation.pull_mem F t (Nat.lt_succ_of_lt hr) hd x hx)

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
