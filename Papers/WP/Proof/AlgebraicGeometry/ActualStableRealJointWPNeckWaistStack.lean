import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistAngle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCuffLift

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

local notation "A" => Fin d₀ → ℝ
variable {D : ReferencePants (actualWPReference g (n + 1) (stable_succ hr))
    (actualWPPeripheral g (n + 1) (stable_succ hr)) g} (F : ClassicalFNCoordinates D 0)

def waistStack : List I₁ → (A) → X₁ → X₁
  | [], _, m => m
  | j :: L, u, m => waistTurn F j (u j) (waistStack L u m)

theorem waistStack_zero (L : List I₁) (m : X₁) : waistStack hr F L 0 m = m := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [waistStack, ih, Pi.zero_apply, waistTurn_zero]

theorem waistStack_cuff (L : List I₁) (u : A) (m : X₁) (j : I₁) :
    cuff D j (waistStack hr F L u m) = cuff D j m := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [waistStack, waistTurn_cuff, ih]

theorem waistStack_comm (L : List I₁) (u : A) (m : X₁) (j : I₁) (r : ℝ) :
    waistStack hr F L u (waistTurn F j r m) = waistTurn F j r (waistStack hr F L u m) := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [waistStack, ih, waistTurn_commute, waistStack]

theorem waistStack_cont (L : List I₁) :
    Continuous (fun p : X₁ × (A) => waistStack hr F L p.2 p.1) := by
  induction L with
  | nil => exact continuous_fst
  | cons i L ih =>
    simp only [waistStack]
    exact (waist_joint hr F i).comp (f := fun p : X₁ × (A) =>
      (waistStack hr F L p.2 p.1, p.2 i)) (ih.prodMk ((continuous_apply i).comp continuous_snd))

theorem waistStack_shift (L : List I₁) (hL : L.Nodup) (u : A) (m : X₁) (j : I₁) (r : ℝ) :
    waistStack hr F L (waistShift j r u) m =
      waistTurn F j (if j ∈ L then r else 0) (waistStack hr F L u m) := by
  induction L with
  | nil => simp [waistStack, waistTurn_zero]
  | cons i L ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hL
    rw [waistStack, ih hd, waistStack]
    by_cases h : i = j
    · subst i
      simp [waistShift, hn, waistTurn_zero, waistTurn_add]
    simp [waistShift, h, Ne.symm h, waistTurn_commute F i j]

theorem waistStack_single (L : List I₁) (hL : L.Nodup) (m : X₁) (j : I₁) (hj : j ∈ L)
    (r : ℝ) : waistStack hr F L (waistShift j r 0) m = waistTurn F j r m := by
  rw [waistStack_shift hr F L hL, ite_eq_left hj, waistStack_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
