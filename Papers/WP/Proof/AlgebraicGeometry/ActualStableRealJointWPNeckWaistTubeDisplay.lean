import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeChart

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

theorem tag_idem (n : X₁) : Z₀ (Z₀ n) = Z₀ n := by
  have hk : 0 < (T.period : ℝ) := by exact_mod_cast T.positive
  obtain ⟨hv, hw⟩ := tubePoint_read hr T.frame T.slots T.nodup T.marked T.period n
  rw [tubePoint, hw, hv, tubePoint]
  congr 1
  funext j
  exact (deckReduce_eq_iff hk _ _).mpr ⟨⌊M₀ n j / T.period⌋, by
    rw [div_eq_iff hk.ne']
    unfold deckReduce
    ring⟩

theorem isolated (n : X₁) (hn : n ∈ T.support) :
    ∀ᶠ m in 𝓝 n, T.display m = T.display n → m = n := by
  have hw := T.window_at n hn
  obtain ⟨_, he, _, ha⟩ := T.display_read n hw
  obtain ⟨u, hu, hπ⟩ := (marked_cover hr t).isLocalHomeomorphOn n ha
  filter_upwards [u.open_source.eventually_mem hu, T.window_near n hw] with m hm hm' he'
  apply u.injOn hm hu
  rw [← hπ, ← he, ← (T.display_read m hm').2.1, he']

def chart : PeriodicChart (X₁) E where
  support := T.support
  display := T.display
  tag := Z₀
  compact := T.compact
  regular := fun n hn => T.display_cont n (T.window_at _ hn)
  isolated := T.isolated
  closed := tubePoint_closed hr T.frame T.slots T.nodup T.marked (by exact_mod_cast T.positive)
  fixed := T.tag_idem
  represented := fun n hn => ⟨T.tag_support n hn.2, T.tag_display n (T.window_at n hn)⟩

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
