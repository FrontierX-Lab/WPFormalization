import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideReads
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCuffAnnihilate

/-! A single physical form seen in each re-marked pants chart. -/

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

local notation "d₀" => WP.dimension g n
open Boundary

def AllRecharts (m : V → X₀) (x : V) (Ω : Alt d₀ 2) : Prop :=
  ∀ (b : B₀) (D : ReferencePants (R₀) (P₀) g) (_ : ClassicalFNCoordinates D 0),
    ∃ F : ClassicalFNCoordinates D 0,
      ContDiffAt ℝ 1 (coords F ∘ move (P₀) 0 C₀ b ∘ m) x ∧
      ∀ v w, Ω ![v,w] = cuffPairing F (move (P₀) 0 C₀ b ∘ m) x v w

def TurnAtlas.Transverse (T : TurnAtlas h p q) : Prop :=
  ∀ (m : V → X₀) (x : V), Represented m x → Active h p q (m x) →
    ∀ Ω : Alt d₀ 2, liouville Ω ≠ 0 → AllRecharts h m x Ω →
    ∀ w : Outside.curves (P₀) p q, Outside.distance (m x) w.val ≤ 1 / 8 →
    ∀ τ : V, (∀ v, Ω ![τ,v] = -(Outside.distance (m x) w.val *
      fderiv ℝ (fun y => Outside.distance (m y) w.val) x v)) →
      T.angular m x ![τ] = 0 ∧ ∀ v, T.horizontalForm m x ![τ,v] = 0

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
