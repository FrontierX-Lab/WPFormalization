import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedJetDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationJetExact

/-! Read the zero jet condition on a stable retained test. -/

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

theorem old_on_test (b : Chart G k) (hb : b.U.val ≤ f ⁻¹ᵁ c.U.val)
    (hi : Function.Injective (algebraMap R T))
    (h : HasFiniteGeometricAutomorphisms (Relative.retained G k))
    (d : ℕ) (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d)
    (hy : pull F t x ∈ actualStablePowerPiece G d) :
    c.readJet d x = 0 ↔ ∃ z ∈ actualStablePowerPiece (Valuation.kept G k h) d,
      Valuation.raiseSection G k h z = pull F t x :=
  (c.after_iff b hb hi d x hx).symm.trans (Valuation.raise_exact G k h b d (pull F t x) hy)

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
