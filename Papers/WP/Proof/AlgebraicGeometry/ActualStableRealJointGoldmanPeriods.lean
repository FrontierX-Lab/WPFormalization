import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTriangle

/-! The strip and both polygons give the same relative period formula. -/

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



variable {i : Fin (WP.dimension g n)}

def total (f : Word → Word → ℝ) : Cut D i → ℝ
  | .inl R => evaluate R.left.chain f + evaluate R.right.chain f
  | .inr R => evaluate R.body.chain f + strip f (D.axis i).deck R.seam.stableLetter

theorem total_add (f h : Word → Word → ℝ) (R : Cut D i) :
    total (fun a b => f a b + h a b) R = total f R + total h R := by
  rcases R with R|R
  · rw [total,total,total,evaluate_add,evaluate_add]
    ring
  rw [total,total,total,evaluate_add,strip,strip,strip]
  ring

theorem total_diff (f : Word → ℝ) (R : Cut D i) :
    total (diff f) R = ((ends R).map f).sum := by
  rcases R with R|R
  · rw [total,R.left.boundary,R.right.boundary,ends,List.map_append,List.sum_append]
    simp
  rw [total,R.body.boundary,strip_diff,ends]
  simp

def relativeFlux (R : Cut D i) (ρ : Raw) (U Y : Co) (a b : Word → ℝ → Mat)
    (B H : Word → Word → Square → Mat) :=
  total (fun g k => surface (B g k) (H g k)) R -
    ((ends R).map fun g => line (a g) (b g) + primitive ρ U (Y g) g).sum

variable {ρ : BorderedWP.MarkedRepresentation P L} {U T : Deck G.val → Mat}
    {a b : Deck G.val → ℝ → Mat} {B H : Deck G.val → Deck G.val → Square → Mat}

theorem relative_periods (hu : pathData ρ U a B) (ht : pathData ρ T b H) (R : Cut D i) (Y : Co) :
    relativeFlux R ρ U Y a b B H = pairing R ρ U T Y := by
  have he : (fun g k => surface (B g k) (H g k)) =
      (fun g k => cup ρ U T g k + diff (fun c => line (a c) (b c)) g k) :=
    funext fun g => funext fun k => triangle hu ht g k
  have hi : total (cup ρ U T) R = interior ρ U T R := by cases R <;> rfl
  rw [relativeFlux,he,total_add,total_diff,hi,pairing,penalty,List.sum_map_add]
  ring

theorem closed_periods (hu : pathData ρ U a B) (ht : pathData ρ T b H)
    (R : Cut D i) (hc : ends R = []) (Y : Co) :
    total (fun g k => surface (B g k) (H g k)) R = pairing R ρ U T Y := by
  simpa only [relativeFlux,hc,List.map_nil,List.sum_nil,sub_zero] using relative_periods hu ht R Y

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
