import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideRotate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetRest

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

open Physical.Boundary Physical.SmoothCurves Physical.Weak
open WP.V5.Local.WeilPetersson
variable {hr} {t} {a : ℝ} (K : MeasuredCut hr t a)
local notation "A" => Fin d₀ → ℝ
local notation "E" => RealModel d₀
local notation "π₁" => forgetMarking (P₁) 0
local notation "J" l:max => Cutoff.target (FiniteCover.piece (H₀) l)
local notation "σ" i:max => OpenLineSection.coord (sectionAt hr t) i
local notation "N" => Fin (Exists.choose (Drop.finite hr))
local notation "Y" i:max x:max => Pieces.curve (Q) i (c₁ x)
open Physical.Holonomy
variable (hr)
variable {D : ReferencePants (actualWPReference g (n + 1) (stable_succ hr))
    (actualWPPeripheral g (n + 1) (stable_succ hr)) g} (F : ClassicalFNCoordinates D 0)

theorem distance_stack (S : List I₁) (u : A) (m : X₁)
    (hm : ∀ j ∈ S, cuff D j m < 1 / 2)
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance m w.val < 1 / 2) :
    Outside.distance (waistStack hr F S u m) w.val = Outside.distance m w.val := by
  induction S with
  | nil => rfl
  | cons j S ih =>
    have he := ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))
    have hj : cuff D j (waistStack hr F S u m) < 1 / 2 :=
      (waistStack_cuff hr F S u m j).trans_lt (hm j (List.mem_cons_self ..))
    exact (Outside.distance_turn F (every_chart h₁) j _ hj w (he.trans_lt hw) (u j)).trans he

theorem slice_shorts (S : List I₁) (m₀ m : X₁) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hm : ∀ j ∈ S, cuff D j (slice hr F S m₀ m) < 1 / 2)
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance m w.val < δ) :
    Outside.distance (slice hr F S m₀ m) w.val < δ := by
  have hl (j) (hj : j ∈ S) : cuff D j m < 1 / 2 := by
    have h := hm j hj
    rwa [slice, waistStack_cuff] at h
  exact (distance_stack hr F S _ m hl w (hw.trans_le hδ)).trans_lt hw

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
