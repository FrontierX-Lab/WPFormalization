import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnTotal

/-! Actual waist turns carry a normalized marking-equivariant atlas. -/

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

theorem turn_atlas (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) :
    Nonempty (TurnAtlas h p q) := by
  obtain ⟨A⟩ := turn_cover h hs hp
  exact ⟨{
    Index := A.I × (B₀)
    f := turnAngle h A
    w := turnWeight h A
    nonneg := turnWeight_nonneg h A
    finite := turnWeight_finite h A
    total := turnWeight_total h A
    invariant := turnWeight_invariant h A hs hp
    shift := turnAngle_shift h A hs hp
    period := turnWeight_period h A
    marking := turnWeight_marking h A
    regular := fun i _ _ hm _ => turnWeight_regular h A (by simp) (turn_plot_regular h hm) i
    smooth := fun i {_} _ _ _ _ hu _ => turnWeight_regular h A le_rfl (turn_plot_analytic h hu) i
  }⟩

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
