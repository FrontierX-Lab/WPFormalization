import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnOffset

/-! Invariance of orbit masses along the entire real action. -/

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
variable (A : Phase h p q)

theorem mass_invariant (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (x : X₀) (t : ℝ) :
    mass h A (pairTurn h p q t x) = mass h A x := by
  have he : mass h A (pairTurn h p q t x) = offset h A t x := by
    apply tsum_congr
    intro b
    unfold massTerm
    rw [pairTurn_marking h hs hp,rest_invariant h A hs hp]
    by_cases hz : rest h A (move (P₀) 0 C₀ b x) = 0
    · rw [hz,zero_mul,zero_mul]
    rw [phase_turn h A hs _ (rest_short h A _ hz)]
  have ht : t - ⌈t⌉ ∈ Icc (-1) 0 := by
    constructor <;> linarith [Int.le_ceil t,Int.ceil_lt_add_one t]
  exact he.trans ((congrArg (fun a => offset h A a x)
    (show t = ↑⌈t⌉ + (t - ↑⌈t⌉) by ring)).trans
    ((offset_period h A (t - ⌈t⌉) ⌈t⌉ x).trans (offset_unit h A ht x)))

theorem rest_continuous : Continuous (rest h A) := by
  let J (x : X₀) := ((intrinsicFN A.F).chart x).val
  have hj : Continuous J := (intrinsicFN A.F).chart.continuous.subtype_val
  have he : rest h A = fun x => turnRest A.j A.level (J x).1 (J x).2 := by
    funext x
    have hh : (J x).1 = fun i => cuff A.D i x := funext (chart_length (intrinsicFN A.F) x)
    rw [hh]
    rfl
  rw [he,continuous_iff_continuousAt]
  intro x
  have h₀ : ContDiffAt ℝ ∞ (fun y : (L₀) × (L₀) => turnRest A.j A.level y.1 y.2) (J x) :=
    turnRest_regular le_rfl A.j A.level (contDiffAt_pi.mp contDiffAt_fst)
      (contDiffAt_pi.mp contDiffAt_snd) (((intrinsicFN A.F).chart x).property)
  exact h₀.continuousAt.comp hj.continuousAt

theorem mass_continuous : Continuous (mass h A) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S,hS⟩ := mass_finite h A x
  have hm : Continuous (fun y => ∑ b ∈ S, massTerm h A b y) := by
    refine continuous_finsetSum S fun b _ => ?_
    exact ((rest_continuous h A).comp ((C₀).continuous b)).mul
      (turnWindow_smooth.continuous.comp ((phase_continuous h A).comp ((C₀).continuous b)))
  apply hm.continuousAt.congr_of_eventuallyEq
  filter_upwards [hS] with y hy
  exact tsum_eq_sum hy

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
