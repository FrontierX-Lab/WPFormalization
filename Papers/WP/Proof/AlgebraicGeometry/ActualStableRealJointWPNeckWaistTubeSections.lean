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

def IsBranch (x : E) (n : X₁) (m : E → X₁) : Prop :=
  m x = n ∧ Represented m x ∧
    ∀ᶠ y in 𝓝 x, R₀ (m y) ∈ T.window ∧ T.display (m y) = y ∧ K.projection i y = π₁ (m y)

theorem display_branch (x : E) (n : X₁) (hn : n ∈ T.chart.indices x) :
    ∃ m, T.IsBranch x n m := by
  obtain ⟨h₀, h₁', _⟩ := (T.chart.mem_indices _ _).mp hn
  have hw := T.window_at n h₀
  change T.display n = x at h₁'
  subst x
  obtain ⟨hx, he, hf, _⟩ := T.display_read n hw
  obtain ⟨u, hu, he'⟩ := chart_lift hr K.waist K.J K.O K.plots i _ hx.2
  let M := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  obtain ⟨b, hb⟩ := (M.orbit_fibres _ _).mp (he'.self_of_nhds.symm.trans he)
  let m := BorderedWP.move (P₁) 0 M b ∘ u
  change m (T.display n) = n at hb
  have hm : Represented m (T.display n) := hu.move M b
  have ht : Tendsto m (𝓝 (T.display n)) (𝓝 n) := by
    simpa only [hb] using hm.continuous.tendsto
  have hd : Tendsto (T.display ∘ m) (𝓝 (T.display n)) (𝓝 (T.display n)) :=
    (T.display_cont _ hw).tendsto.comp ht
  obtain ⟨U, hU, hi⟩ := stack_germ K i hx hf
  refine ⟨m, hb, hm, ?_⟩
  filter_upwards [he', ht.eventually (T.window_near n hw), hd hU, hU] with y hy hw' hd' hy'
  have hπ : K.projection i y = π₁ (m y) :=
    hy.trans ((M.orbit_fibres _ _).mpr ⟨b, rfl⟩)
  exact ⟨hw', hi hd' hy' ((T.display_read _ hw').2.1.trans hπ.symm), hπ⟩

theorem sections (x : E) :
    ∃ s : T.chart.Sections x, ∀ n ∈ T.chart.indices x, T.IsBranch x n (s.lift n) := by
  classical
  have h (n : X₁) : ∃ m, n ∈ T.chart.indices x → T.IsBranch x n m := by
    by_cases hn : n ∈ T.chart.indices x
    · obtain ⟨m, hm⟩ := T.display_branch x n hn
      exact ⟨m, fun _ => hm⟩
    exact ⟨fun _ => n, fun h' => (hn h').elim⟩
  choose m hm using h
  refine ⟨⟨m, fun n hn => (hm n hn).1, fun n hn => (hm n hn).2.1.continuous, ?_⟩, hm⟩
  intro n hn he
  subst x
  have hw := T.window_at n hn
  have hd := T.display_cont n hw
  let m' := m (Z₀ n)
  have h₀ : T.IsBranch (T.display n) (Z₀ n) m' := hm _ (T.chart.tag_mem n hn)
  have hπ : ∀ᶠ z in 𝓝 n, π₁ ((m' ∘ T.display) z) = π₁ z := by
    filter_upwards [hd.eventually h₀.2.2, T.window_near n hw] with z hz hw'
    exact hz.2.2.symm.trans (T.display_read z hw').2.1
  have ha := (T.display_read n hw).2.2.2
  have he' := tubePoint_agree hr T.frame T.slots T.nodup T.marked T.positive
    (h₀.2.1.continuous.comp hd) continuousAt_id hπ ha
  filter_upwards [he'] with z hz
  apply hz.mpr
  simp only [Function.comp_apply, h₀.1, id_eq, T.tag_idem]

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
