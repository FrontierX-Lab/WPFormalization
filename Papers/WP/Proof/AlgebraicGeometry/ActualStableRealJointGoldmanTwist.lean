import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanVelocity

/-! Compute the tangent of the actual separating and nonseparating twist paths. -/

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


theorem turn_zero (ρ : Raw) (i : Fin d₀) : turn F ρ i 0 = ρ :=
  (F.physicalTwists ρ i 0).unique (turn_eq F _ _ _)
    (original_physicalTwistRelation_zero i ρ (axial F ρ i))

theorem turn_regular (ρ : Raw) (i : Fin d₀) :
    Regular (turn F ρ i) (0 : ℝ) := by
  have h : Regular (fun _ : ℝ => ρ) 0 := fun _ => Liftable.const _
  exact h.turns F i (t := id) contDiffAt_id

def tangent (ρ : Raw) (i : Fin d₀) := velocity (turn_regular F ρ i) 1

theorem tangent_along (ρ : Raw) (i : Fin d₀) :
    Along (turn F ρ i) (tangent F ρ i) :=
  velocity_along (turn_regular F ρ i) id rfl (hasDerivAt_id _)

theorem tangent_cocycle (ρ : Raw) (i : Fin d₀) : Cocycle ρ (tangent F ρ i) := by
  have h := (tangent_along F ρ i).cocycle
  rwa [turn_zero] at h

variable (ρ : BorderedWP.MarkedRepresentation P L) (i : Fin (WP.dimension g n)) (A : SL₂)
    (hA : NormalizesImageAxis ρ.val (D.axis i).deck A)

include hA in
theorem tangent_left (b : Word) (hb : b ∈ componentStabilizer (D.axis i) (D.sides i).left) :
    tangent F ρ i b = 0 := by
  apply (tangent_along F ρ i b).unique
  exact (Jet.const _).congr (Eventually.of_forall fun t =>
    ((turn_sides F ρ i t A hA).2.1 ⟨b,hb⟩).symm)

include hA in
theorem tangent_right (b : Word) (hb : b ∈ componentStabilizer (D.axis i) (D.sides i).right) :
    tangent F ρ i b = generator A - act (ρ.val.hom b) (generator A) := by
  have ha : Liftable (physicalAxisTranslation A) (0 : ℝ) :=
    axis_move (Entries.const _) (t := id) contDiffAt_id
  obtain ⟨Z,hz⟩ := direction ha.inv 1
  have hm := (axis_jet A).conjugation (hz id rfl (hasDerivAt_id _)) (Jet.const (ρ.val.hom b))
  simp only [axis_at_zero,map_zero,add_zero,one_mul,inv_one,mul_one] at hm
  apply (tangent_along F ρ i b).unique
  exact hm.congr (Eventually.of_forall fun t =>
    ((turn_sides F ρ i t A hA).2.2 ⟨b,hb⟩).symm)

include hA in
theorem tangent_letter (U : NonseparatingSides (D.sides i)) :
    tangent F ρ i U.stableLetter = generator A := by
  have hm := (axis_jet A).mul (Jet.const (ρ.val.hom U.stableLetter))
  simp only [map_zero,add_zero] at hm
  apply (tangent_along F ρ i U.stableLetter).unique
  exact hm.congr (Eventually.of_forall fun t => (turn_hnn F ρ i t A hA U).2.2.symm)

end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
