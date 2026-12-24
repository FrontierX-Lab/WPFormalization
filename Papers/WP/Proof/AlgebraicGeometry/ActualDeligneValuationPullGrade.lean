import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAlignment
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneActualLocalTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalFrameSpecialize

/-! Degree preservation under arbitrary affine base change. -/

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


variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt R) g n)
    (t : pt T ⟶ pt R)

local notation "W" => cartesianStableFamily F t
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)

theorem pull_mem [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d)
    (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d) :
    pull F t x ∈ actualStablePowerPiece W d := by
  obtain ⟨r,⟨v⟩⟩ := local_basis F hr hd
  rw [← v.span] at hx
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := v.val)).mp hx
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [Algebra.smul_def, map_mul, pull_scalar, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ ((v.specialize t hr hd).mem i)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
