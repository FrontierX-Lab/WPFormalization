import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationFrameColumns

/-! An adapted frame on the model for a specified generic comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained



open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase

variable {V : Type} [CommRing V]
    {K : Type} [CommRing K] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g n)
    (G : StableMarkedCurveFamily (pt V) g (n + 1))

variable (t : pt K ⟶ pt V)
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)


variable (k : Fin (n + 1))
    (h : HasFiniteGeometricAutomorphisms
      (Relative.retained
        (cartesianStableFamily G t) k))
    (e : cartesianStableFamily F t ≅
      kept (cartesianStableFamily G t) k h)

local notation "E" => kept W k h
variable (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d)
variable (c : Chart G k) {r : ℕ} (x : SectionBasis F d r)

structure IntegralFrame where
  frame : SectionBasis G d (r + d)
  old (j : Fin r) :
    pull G t (frame.val (Fin.castAdd d j)) = raiseSection W k h (forward e (pull F t (x.val j)))
  jet (j : Fin d) :
    letI := c.algebra
    c.readJet d (frame.val (Fin.natAdd r j)) = Jets.mk (R := V) c.t d (c.t ^ j.val)

include hr hd in
theorem integral_frame [Algebra V K] [IsLocalRing V] [Algebra ℂ V] [IsLocalRing K]
    (ht : t = Spec.map (CommRingCat.ofHom (algebraMap V K)))
    (hi : Function.Injective (algebraMap V K))
    (hU : ∀ a ∈ actualStablePowerPiece F d, ∃ y ∈ actualStablePowerPiece G d,
      pull G t y = raiseSection W k h (forward e (pull F t a)))
    (hL : ∀ y ∈ actualStablePowerPiece G d, ∀ z ∈ actualStablePowerPiece E d,
      pull G t y = raiseSection W k h z →
        ∃ a ∈ actualStablePowerPiece F d, pull F t a = forward e.symm z) :
    Nonempty (IntegralFrame F G t k h e c x) := by
  subst t
  obtain ⟨a⟩ := adapted_of_integral F G k h e hr hd c x hi hU hL
  exact ⟨⟨a.frame,a.old,a.jet⟩⟩

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
