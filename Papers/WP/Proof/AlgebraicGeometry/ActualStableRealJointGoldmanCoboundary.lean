import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanComparison

/-! A simultaneous conjugation of the entire holonomy is annihilated by the relative pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)


def dual (T : Co) (X : Mat) (a : Word) := - trace X (T a)

theorem trace_cob (ρ : Raw) (X : Mat) (a : Word) (Y : Mat) :
    trace (cob ρ X a) (act (ρ.val.hom a) Y) = trace X (act (ρ.val.hom a) Y) - trace X Y := by
  rw [cob,trace_comm,trace_sub,trace_act,trace_comm,trace_comm Y]

theorem cup_left {ρ : Raw} {T : Co} (h : Cocycle ρ T) (X : Mat) :
    cup ρ (cob ρ X) T = diff (dual T X) := by
  funext a b
  rw [cup,trace_cob,diff,dual,dual,dual,h a b,trace_add]
  ring

theorem penalty_left {ρ : Raw} {T Y : Co} {m : List Word}
    (h : EndCondition ρ m T Y) (X : Mat) :
    penalty ρ m (cob ρ X) Y = (m.map (dual T X)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [primitive,trace_cob,dual,h b hb,cob,trace_sub,neg_sub]

theorem pairing_left {i : Fin d₀} (R : Cut D i) {ρ : Raw} {T Y : Co} (h : Cocycle ρ T)
    (he : EndCondition ρ (ends R) T Y) (X : Mat) : pairing R ρ (cob ρ X) T Y = 0 := by
  rw [pairing,penalty_left he]
  rcases R with R|R
  · rw [interior,cup_left h,R.left.boundary,R.right.boundary,ends,List.map_append,
      List.sum_append]
    simp only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,add_zero]
    ring
  rw [interior,cup_left h,R.body.boundary,strip_diff,ends]
  simp only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,add_zero]
  ring


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
