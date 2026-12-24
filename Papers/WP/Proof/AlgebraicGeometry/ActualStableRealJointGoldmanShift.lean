import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanDeveloped

/-! The cut pairing on a closed surface is insensitive to both choices of base frame. -/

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

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


variable {ρ : BorderedWP.MarkedRepresentation P L} {U V' : Deck G.val → Mat}
    {i : Fin (WP.dimension g n)}

def shifted (ρ : Raw) (U : Co) (X : Mat) := U + cob ρ X

theorem shifted_cocycle (h : Cocycle ρ U) (X : Mat) : Cocycle ρ (shifted ρ U X) := by
  intro a b
  simp only [shifted,Pi.add_apply,cob,h a b,map_mul,act_mul,map_add,map_sub]
  abel

theorem shifted_total (h : Cocycle ρ U) (k : Cocycle ρ V') (X Y : Mat)
    (R : Cut D i) (hc : ends R = []) :
    total (cup ρ (shifted ρ U X) (shifted ρ V' Y)) R = total (cup ρ U V') R := by
  have h₁ : cup ρ (shifted ρ U X) (shifted ρ V' Y) =
      fun a b => cup ρ U (shifted ρ V' Y) a b + diff (dual (shifted ρ V' Y) X) a b := by
    rw [← cup_left (shifted_cocycle k Y)]
    funext a b
    simp only [cup,shifted, Pi.add_apply]
    rw [trace_comm (_ + _),trace_add,trace_comm _ (U a),trace_comm _ (cob _ _ a)]
  have h₂ : cup ρ U (shifted ρ V' Y) =
      fun a b => cup ρ U V' a b + diff (primitive ρ U Y) a b := by
    funext a b
    rw [shifted,cup_add,cup_cob h]
  rw [h₁,total_add,total_diff,h₂,total_add,total_diff,hc]
  simp

theorem shifted_pairing (h : Cocycle ρ U) (k : Cocycle ρ V') (X Y : Mat)
    (R : Cut D i) (hc : ends R = []) :
    pairing R ρ (shifted ρ U X) (shifted ρ V' Y) 0 = pairing R ρ U V' 0 := by
  have he (U V' : Co) : pairing R ρ U V' 0 = total (cup ρ U V') R := by
    have hi : interior ρ U V' R = total (cup ρ U V') R := by cases R <;> rfl
    rw [pairing,penalty,hi,hc,List.map_nil,List.sum_nil,sub_zero]
  rw [he,he,shifted_total h k X Y R hc]
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
