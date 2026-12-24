import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSeparating

/-! Contract the relative cup on a nonseparating cut, including the two HNN triangles. -/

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


def returnEdge (a k : Word) := k⁻¹ * a * k

def strip (f : Word → Word → ℝ) (a k : Word) := f a k - f k (returnEdge a k)

theorem strip_diff (f : Word → ℝ) (a k : Word) :
    strip (diff f) a k = f a - f (returnEdge a k) := by
  rw [strip,diff,diff,returnEdge,← mul_assoc k, mul_inv_cancel_left]
  ring

structure Loop (D : ReferencePants G P g) (i : Fin d₀) where
  seam : NonseparatingSides (D.sides i)
  body : Polygon (componentStabilizer (D.axis i) (D.sides i).left)
    [returnEdge (D.axis i).deck seam.stableLetter] [(D.axis i).deck]

variable {i : Fin (WP.dimension g n)}

def Loop.form (R : Loop D i) (ρ : Raw) (U T : Co) (Y : Mat) :=
  relative ρ R.body.chain R.body.ends U T Y +
  strip (cup ρ U T) (D.axis i).deck R.seam.stableLetter

theorem Loop.tangent_return (R : Loop D i) (ρ : Raw) (A : SL₂)
    (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) :
    tangent F ρ i (returnEdge (D.axis i).deck R.seam.stableLetter) = 0 := by
  apply tangent_left F ρ i A hA
  exact R.seam.conjugateEdgeLeft ⟨(D.axis i).deck,by
    rw [(D.sides i).edgeCyclic]
    exact Subgroup.mem_zpowers _⟩

theorem Loop.strip_tangent (R : Loop D i) (ρ : Raw) (U : Co) (A : SL₂)
    (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) :
    strip (cup ρ U (tangent F ρ i)) (D.axis i).deck R.seam.stableLetter =
      trace (U (D.axis i).deck) (generator A) := by
  rw [strip,cup,cup,tangent_letter F ρ i A hA R.seam,R.tangent_return F ρ A hA,map_zero]
  have hz (Z : Mat) : trace Z 0 = 0 := by simp [trace]
  rw [hz,sub_zero]
  exact axis_primitive ρ U _ A hA

theorem strip_add (ρ : Raw) (U T S : Co) (a k : Word) :
    strip (cup ρ U (T + S)) a k =
      strip (cup ρ U T) a k + strip (cup ρ U S) a k := by
  simp only [strip,cup_add]
  ring

theorem Loop.contraction (R : Loop D i) {ρ : Raw} {U : Co}
    (h : Cocycle ρ U) (A : SL₂) (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) (Y : Mat) :
    R.form ρ U (tangent F ρ i + cob ρ Y) Y =
      trace (U (D.axis i).deck) (generator A) := by
  have he : cup ρ U (cob ρ Y) = diff (primitive ρ U Y) :=
    funext fun a => funext fun b => cup_cob h Y a b
  rw [form,relative,evaluate_cob h R.body.supported Y (tangent_left_add F _ _ hA _),
    R.body.boundary,strip_add,R.strip_tangent F ρ U A hA,he,strip_diff]
  simp only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,add_zero]
  ring


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
