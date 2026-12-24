import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetVanish

/-! A physical turn atlas whose angular and horizontal forms kill all other short turns. -/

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

theorem transverse_atlas (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) :
    ∃ T : TurnAtlas h p q, TurnAtlas.Transverse h T := by
  obtain ⟨A⟩ := sheetTurn_cover h hs hp
  let T := sheetAtlas h A hs hp
  refine ⟨T,fun m x hm ha Ω hn hc w hw τ hτ => ?_⟩
  apply T.transverse_zero ha τ
  intro i hi
  change Σ j : A.I, Sheet h (A.seed j) at i
  have hz : i.2.val.1 (m x) ≠ 0 := by
    change sheetTurnWeight h A i (m x) * turnWindow (sheetTurnAngle h A i (m x)) ≠ 0 at hi
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hi)
  obtain ⟨hr,hf⟩ := sheetAxes_vanish h hm Ω hn hc w hw hτ (A.seed i.1) i.2 hz
  have ht := sheetScale_vanish h hm Ω hn hc w hw hτ A i.1
  exact ⟨hf.2,((ht.mul hr).mul (hf.comp (turnWindow_smooth.differentiable (by simp) _))).2⟩

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
