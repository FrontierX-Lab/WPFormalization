import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPolygon

/-! Contract the separating Goldman pairing, allowing arbitrary moving conjugators. -/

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


structure Separating (D : ReferencePants G P g) (i : Fin d₀) where
  separates : IsSeparatingCut (D.sides i)
  left : Polygon (componentStabilizer (D.axis i) (D.sides i).left) [] [(D.axis i).deck]
  right : Polygon (componentStabilizer (D.axis i) (D.sides i).right) [(D.axis i).deck] []

variable {i : Fin (WP.dimension g n)}

def Separating.form (R : Separating D i) (ρ : Raw) (U T : Co) (Y Z : Mat) :=
  relative ρ R.left.chain R.left.ends U T Y +
  relative ρ R.right.chain R.right.ends U T Z

theorem tangent_left_add (ρ : Raw) (A : SL₂)
    (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) (Y : Mat)
    (b : Word) (hb : b ∈ componentStabilizer (D.axis i) (D.sides i).left) :
    (tangent F ρ i + cob ρ Y) b = cob ρ Y b := by
  rw [Pi.add_apply,tangent_left F ρ i A hA b hb,zero_add]

theorem tangent_right_add (ρ : Raw) (A : SL₂)
    (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) (Y : Mat)
    (b : Word) (hb : b ∈ componentStabilizer (D.axis i) (D.sides i).right) :
    (tangent F ρ i + cob ρ Y) b = cob ρ (generator A + Y) b := by
  rw [cob_add,Pi.add_apply,Pi.add_apply,tangent_right F ρ i A hA b hb]
  rfl

theorem Separating.contraction (R : Separating D i) {ρ : Raw} {U : Co}
    (h : Cocycle ρ U) (A : SL₂) (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) (Y : Mat) :
    R.form ρ U (tangent F ρ i + cob ρ Y) Y (generator A + Y) =
      trace (U (D.axis i).deck) (generator A) := by
  rw [form,relative,evaluate_cob h R.left.supported Y (tangent_left_add F _ _ hA _),
    R.left.boundary,relative,evaluate_cob h R.right.supported _ (tangent_right_add F _ _ hA _),
    R.right.boundary]
  simp only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,add_zero,sub_zero,
    primitive_add,axis_primitive ρ U _ A hA]
  ring


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
