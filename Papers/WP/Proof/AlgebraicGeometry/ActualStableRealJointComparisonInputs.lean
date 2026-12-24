import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPositiveSlices
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPositiveGeometry

/-! Place the local tangent comparison, the oriented boundary and the FN charts on
one joint atlas. No integration identity is required in the square comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External MeasureTheory WP.V5.GenuineChildCut



structure ComparisonInputs : Prop where
  frames : ∀ g n, ∀ h : WP.Stable g n, Drop.positiveFrames h
  divisor : ∀ (g : ℕ) (m : ℤ) (d : List ℤ),
    2 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    let L := (m + 1) :: d
    12 * (geometricPsi g (1 :: 0 :: L) - Clutch.Separating.oriented g L) =
      geometricPsi (g - 1) (List.replicate 4 0 ++ L)
  charts : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i),
    0 < WP.dimension g n → Physical.LocalComparison hs L hL

namespace ComparisonInputs

variable (C : ComparisonInputs)

include C in
theorem boundary : Descendant.PrimitiveBoundary := by
  intro r m d hg hm hd he
  refine (Clutch.Separating.primitive_test r ((m + 1) :: d) hg
    (Nat.succ_pos _) ?_).mpr (C.divisor r m d hg hm hd he)
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h
  · omega
  exact le_trans (by decide) (hd i h).1

include C in
theorem columns : PositiveColumns :=
  fun r s h => Drop.columns_of_frames h (C.frames r s h)

def theory := positiveTheory (Physical.positive C.charts) C.columns C.boundary

def geometry : WeilPeterssonGeometry.{0,0} C.theory :=
  positiveGeometry (Physical.positive C.charts) C.columns C.boundary C.theory

theorem psi : C.theory.psi = geometricPsi := rfl

theorem mixed (m : ℕ) (d : Fin n → ℕ) :
    mixedIntegral (C.geometry.classes g n) m d = actualMixed hr m d :=
  positive_mixed hr (Physical.positive C.charts) C.columns C.boundary C.theory m d

theorem measure (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    (C.geometry.wpMeasure g n L).map (actualWPStableModuliEquiv g n L hs hL) =
      actualWPStableMeasure g n hs L hL :=
  positive_measure (Physical.positive C.charts) C.columns C.boundary C.theory L hs hL

theorem volume (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    wpVolume C.geometry g n L = (actualWPStableMeasure g n hs L hL Set.univ).toReal :=
  physical_volume_eq (Physical.physical C.charts) C.columns.forgetful
    (sorted_of_boundary C.boundary) C.theory L hs hL

end ComparisonInputs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
