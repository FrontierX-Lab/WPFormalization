import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClassResidues

/-! The scalar jump for trace primitives and its exact cusp defect. -/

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



variable {ρ : BorderedWP.MarkedRepresentation P L} {U W : Deck G.val → Mat}
    {a : Deck G.val} {X Y : Mat} {z : Deck G.val → ℝ}

def traceJump (ρ : Raw) (U : Co) (z : Word → ℝ) (a : Word) (K : Mat) :=
  trace (U a) (act (ρ.val.hom a) K) - z a

theorem traceJump_mul (hu : Cocycle ρ U) (hz : cup ρ U W = diff z) (b c : Word) (K : Mat) :
    traceJump ρ U z (b * c) K =
      traceJump ρ U z b (W c + act (ρ.val.hom c) K) + traceJump ρ U z c K := by
  have h := congrFun (congrFun hz b) c
  simp only [cup, diff] at h
  simp only [traceJump, hu b c, map_mul, act_mul, map_add]
  rw [trace_comm (_ + _), trace_add, trace_comm _ (U b), trace_act,
    trace_comm _ (U c), trace_add, h]
  ring

theorem traceJump_end (hu : Cocycle ρ U) (hw : Cocycle ρ W) (hz : cup ρ U W = diff z)
    (hx : U a = cob ρ X a) (hy : W a = cob ρ Y a) (K : Mat) :
    traceJump ρ U z a K =
      trace X (W a + act (ρ.val.hom a) K) - trace X K - residue ρ U W z (ConjClasses.mk a) := by
  rw [residue_value hu hw hz hx hy, traceJump, primitive, hx, hy, cob, cob, trace_add,
    trace_sub, trace_comm (_ - _), trace_sub, trace_act,
    trace_comm (_ - _), trace_sub, trace_act, trace_comm Y X, trace_comm K X,
    trace_comm _ X, trace_comm (act _ Y) X]
  ring

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
