import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetCover

/-! Allocation of a normalized weight to every distinct chart. -/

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

variable (A : sheetTurnCover h p q)
local notation "Slot" => Σ i : A.I, Sheet h (A.seed i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞}

def sheetTurnScale (i : A.I) (x : X₀) := allocation A.key (fun j => sheetMass h (A.seed j) x) i

def sheetTurnWeight (i : Slot) (x : X₀) :=
  sheetTurnScale h A i.1 x * i.2.val.1 x

def sheetTurnAngle (i : Slot) (x : X₀) := i.2.val.2 x

theorem sheetTurnWeight_nonneg (i : Slot) (x : X₀) : 0 ≤ sheetTurnWeight h A i x :=
  by
    rcases i with ⟨j,u⟩
    obtain ⟨b,rfl⟩ := sheet_surjective h (A.seed j) u
    exact mul_nonneg (allocation_nonneg A.key (fun _ => sheetMass_nonneg h _ _) _)
      (sheetRest_nonneg h _ _)

theorem sheetTurnWeight_invariant (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    (i : Slot) (t : ℝ) (x : X₀) :
    sheetTurnWeight h A i (pairTurn h p q t x) = sheetTurnWeight h A i x := by
  rcases i with ⟨j,u⟩
  obtain ⟨b,rfl⟩ := sheet_surjective h (A.seed j) u
  unfold sheetTurnWeight sheetTurnScale
  simp only [sheet,sheetPair,Function.comp_apply,sheetMass_invariant h _ hs hp,pairTurn_marking h
    hs hp,sheetRest_invariant h _ hs hp]

theorem sheetTurnAngle_shift (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    (i : Slot) (x : X₀) (hx : sheetTurnWeight h A i x ≠ 0) (t : ℝ) :
    sheetTurnAngle h A i (pairTurn h p q t x) = sheetTurnAngle h A i x + t := by
  rcases i with ⟨j,u⟩
  obtain ⟨b,rfl⟩ := sheet_surjective h (A.seed j) u
  have hr : sheetRest h (A.seed j) (move (P₀) 0 C₀ b x) ≠ 0 := right_ne_zero_of_mul hx
  simp only [sheetTurnAngle,sheet,sheetPair,Function.comp_apply,pairTurn_marking h hs hp,
    phase_turn h _ hs _ (sheetRest_short h _ _ hr)]

theorem sheetTurnWeight_regular {m : E → X₀} {x : E} (hk : k ≤ ∞)
    (hu : sheetTurnPlot h (p := p) (q := q) k m x) (i : Slot) :
    ContDiffAt ℝ k (sheetTurnWeight h A i ∘ m) x ∧ ContDiffAt ℝ k (sheetTurnAngle h A i ∘ m) x := by
  have hv (j) := sheetMass_regular h (A.seed j) hk hu
  have ht : ContDiffAt ℝ k (sheetTurnScale h A i.1 ∘ m) x := by
    refine ContDiffAt.mul (turn_prod _ (fun z j => 1 - activate (sheetMass h (A.seed j) (m z)))
      (fun j => ?_)) ?_
    · exact contDiffAt_const.sub ((activate_smooth.of_le hk).contDiffAt.comp x (hv j))
    exact ((portion_smooth _).of_le hk).comp x (hv i.1)
  rcases i with ⟨j,u⟩
  obtain ⟨b,rfl⟩ := sheet_surjective h (A.seed j) u
  have hB := hu.2 (A.seed j) b
  exact ⟨ht.mul hB.1,hB.2⟩


end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
