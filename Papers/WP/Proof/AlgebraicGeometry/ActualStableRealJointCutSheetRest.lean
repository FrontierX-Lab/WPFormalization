import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideReads
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideRotate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnReal

/-! Using only waist lengths and the gate in the transverse weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ

variable (A : Phase h p q)


theorem every_chart (E : ReferencePants (R₀) (P₀) g) :
    Nonempty (ClassicalFNCoordinates E 0) :=
  Leading.Fixed.exists_chart (S := Leading.Fixed.mk g n h 0 (fun _ => le_rfl)) E

def sheetRest (x : X₀) : ℝ :=
  turnRest A.j A.level (fun i => cuff A.D i x) 0 * Outside.gate A.D p q x

theorem sheetRest_nonneg (x : X₀) : 0 ≤ sheetRest h A x :=
  mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _)) (Outside.gate_nonneg _ _ _ _)

theorem sheetRest_short (x : X₀) (hx : sheetRest h A x ≠ 0) : cuff A.D A.j x < turnRadius := by
  by_contra! hc
  apply hx
  rw [sheetRest,turnRest,Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg A.level) (sub_nonpos.mpr hc)),
    mul_zero,zero_mul]

theorem sheetRest_turn (x : X₀) (i : I₀) (hi : cuff A.D i x < 1 / 2) (t : ℝ) :
    sheetRest h A (waistTurn A.F i t x) = sheetRest h A x := by
  rw [sheetRest,Outside.gate_turn A.F (every_chart h) i x hi]
  simp only [sheetRest,waistTurn_cuff]

theorem sheetRest_shift (x : X₀) (t : ℝ) :
    sheetRest h A (waistTurn A.F A.j t x) = sheetRest h A x := by
  by_cases hx : cuff A.D A.j x < turnRadius
  · exact sheetRest_turn h A x A.j (hx.trans_le (min_le_left _ _)) t
  have hy : ¬ cuff A.D A.j (waistTurn A.F A.j t x) < turnRadius := by
    rwa [waistTurn_cuff]
  exact (not_ne_iff.mp (mt (sheetRest_short h A _) hy)).trans
    (not_ne_iff.mp (mt (sheetRest_short h A x) hx)).symm

theorem sheetRest_invariant (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (x : X₀) (t : ℝ) :
    sheetRest h A (pairTurn h p q t x) = sheetRest h A x := by
  have haux (y : X₀) (s : ℝ) (hy : sheetRest h A y ≠ 0) :
      sheetRest h A (pairTurn h p q s y) = sheetRest h A y := by
    rw [pairTurn_eq h hs A.F A.based y (sheetRest_short h A y hy),sheetRest_shift]
  by_cases hx : sheetRest h A x = 0
  · by_cases hz : sheetRest h A (pairTurn h p q t x) = 0
    · exact hz.trans hx.symm
    have hw := haux _ (-t) hz
    rw [← pairTurn_add h hs hp,add_neg_cancel,pairTurn_zero h hs hp] at hw
    exact hw.symm
  exact haux _ _ hx


end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
