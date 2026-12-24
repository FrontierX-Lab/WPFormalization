import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetWeight

/-! Period shift and re-marking preserve the slots of the refined atlas. -/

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

variable (A : sheetTurnCover h p q)
local notation "Slot" => Σ i : A.I, Sheet h (A.seed i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞}


theorem sheetTurnWeight_period :
    ∃ e : Equiv.Perm (Slot), ∀ i x, sheetTurnWeight h A (e i) x = sheetTurnWeight h A i x ∧
      sheetTurnAngle h A (e i) x = sheetTurnAngle h A i x - 1 := by
  choose d hd using fun j => sheet_shift h (A.seed j) (-1)
  refine ⟨Equiv.sigmaCongrRight d,fun i x => ?_⟩
  change sheetTurnScale h A i.1 x * (d i.1 i.2).val.1 x = _ ∧ (d i.1 i.2).val.2 x = _
  rw [(hd i.1 i.2 x).1,(hd i.1 i.2 x).2,Int.cast_neg,Int.cast_one,← sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

theorem sheetTurnWeight_marking (b : B₀) :
    ∃ e : Equiv.Perm (Slot), ∀ i x,
      sheetTurnWeight h A i (move (P₀) 0 C₀ b x) = sheetTurnWeight h A (e i) x ∧
      sheetTurnAngle h A i (move (P₀) 0 C₀ b x) = sheetTurnAngle h A (e i) x := by
  choose d hd using fun j => sheet_change h (A.seed j) b
  refine ⟨Equiv.sigmaCongrRight d,fun i x => ?_⟩
  change _ = sheetTurnScale h A i.1 x * (d i.1 i.2).val.1 x ∧ _ = (d i.1 i.2).val.2 x
  rw [(hd i.1 i.2 x).1,(hd i.1 i.2 x).2]
  simp only [sheetTurnWeight,sheetTurnAngle,sheetTurnScale,sheetMass_marking,and_self]

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
