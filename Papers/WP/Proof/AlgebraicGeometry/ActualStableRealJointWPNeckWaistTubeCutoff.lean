import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeSpeed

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

def cutoff (x : E) : ℝ := rise (1 / 4) (T.mass x)

theorem cutoff_regular : ContDiff ℝ 1 T.cutoff := (rise_smooth _).comp T.mass_regular

theorem cutoff_center : ∀ᶠ y in 𝓝 (T.display T.marked), T.cutoff y = 1 := by
  have h : 2 * (1 / 4 : ℝ) < T.mass (T.display T.marked) :=
    lt_of_lt_of_le (by norm_num) T.mass_center
  filter_upwards [T.mass_regular.continuous.continuousAt.eventually (lt_mem_nhds h)]
    with y hy using rise_right (by norm_num) hy.le

theorem cutoff_covered : tsupport T.cutoff ⊆ {x | T.mass x ≠ 0} := by
  intro x hx he
  have h : T.mass x < 1 / 4 := by rw [he]; norm_num
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
  filter_upwards [T.mass_regular.continuous.continuousAt.eventually (gt_mem_nhds h)]
    with y hy using rise_left (by norm_num) hy.le

theorem cutoff_compact : HasCompactSupport T.cutoff :=
  T.mass_compact.of_isClosed_subset (isClosed_tsupport _) fun _ h =>
    subset_tsupport T.mass (T.cutoff_covered h)

theorem mass_interior {x : E} (hx : T.mass x ≠ 0) : x ∈ interior hr i := by
  obtain ⟨n, hn, rfl⟩ := T.mass_covered (subset_tsupport T.mass hx)
  exact (T.display_read n (T.window_at _ hn)).1

theorem cutoff_speed {x τ : E} (h : fderiv ℝ T.mass x τ = 0) :
    fderiv ℝ T.cutoff x τ = 0 := by
  change fderiv ℝ (rise (1 / 4) ∘ T.mass) x τ = 0
  rw [fderiv_comp x ((rise_smooth _).differentiable one_ne_zero _)
    (T.mass_regular.differentiable one_ne_zero _), ContinuousLinearMap.comp_apply, h, map_zero]

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
