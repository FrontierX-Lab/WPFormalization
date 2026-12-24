import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeDisplay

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
namespace WaistTube
variable {K} {i : Index (families (stable_succ hr))} (T : WaistTube K i)

local notation "M₀" => motion hr T.frame T.slots T.marked
local notation "R₀" => slice hr T.frame T.slots T.marked
local notation "Z₀" => tubePoint hr T.frame T.slots T.marked T.period

def mass : E → ℝ := T.chart.trace T.weight

theorem weight_invariant (n : X₁) : T.weight (Z₀ n) = T.weight n :=
  congrArg T.bump.weight (tubePoint_read hr T.frame T.slots T.nodup T.marked T.period n).2

theorem mass_nonneg (x : E) : 0 ≤ T.mass x :=
  Finset.sum_nonneg fun n _ => (T.bump.bounds (R₀ n)).1

theorem weight_index (n : X₁) (hn : T.weight n ≠ 0) :
    Z₀ n ∈ T.chart.indices (T.display n) := by
  have h : R₀ n ∈ tsupport T.bump.weight := subset_tsupport T.bump.weight hn
  exact (T.chart.mem_indices _ _).mpr ⟨T.tag_support _ h,
    T.tag_display _ (T.bump.inside h), T.tag_idem _⟩

theorem mass_ge (n : X₁) : T.weight n ≤ T.mass (T.display n) := by
  by_cases hw : T.weight n = 0
  · rw [hw]
    exact T.mass_nonneg _
  calc
    _ = T.weight (Z₀ n) := (T.weight_invariant n).symm
    _ ≤ _ := Finset.single_le_sum (f := T.weight)
      (fun m _ => (T.bump.bounds (R₀ m)).1) (T.weight_index n hw)

theorem mass_center : 1 ≤ T.mass (T.display T.marked) := by
  have h : T.weight T.marked = 1 := by
    rw [weight, slice_fixed]
    exact T.bump.center.self_of_nhds
  exact h.ge.trans (T.mass_ge _)

theorem mass_covered : tsupport T.mass ⊆ T.display '' T.support := by
  have hc := T.compact.image_of_continuousOn
    (show ContinuousOn T.display T.support from
      fun n hn => (T.display_cont n (T.window_at _ hn)).continuousWithinAt)
  refine closure_minimal ?_ hc.isClosed
  intro y hy
  by_contra h
  apply hy
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨ha, hb, _⟩ := (T.chart.mem_indices _ _).mp hn
  exact (h ⟨n, ha, hb⟩).elim

theorem mass_compact : HasCompactSupport T.mass :=
  (T.compact.image_of_continuousOn (show ContinuousOn T.display T.support from
    fun n hn => (T.display_cont n (T.window_at _ hn)).continuousWithinAt)).of_isClosed_subset
      (isClosed_tsupport _) T.mass_covered

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
