import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeAgreement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBranchTrace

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

structure WaistTube (i : J₀) where
  pants : ReferencePants (R₁) (P₁) g
  frame : ClassicalFNCoordinates pants 0
  slots : List I₁
  nodup : slots.Nodup
  period : ℕ
  positive : 0 < period
  marked : X₁
  window : Set X₁
  isOpen : IsOpen window
  bump : MarkedBump hr marked window
  maps : X₁ → (A) → E
  regular : ∀ n ∈ window, ∀ v, ContinuousAt (uncurry maps) (n, v)
  periodic : ∀ n ∈ window, ∀ j v, maps n (waistShift j period v) = maps n v
  active : ∀ n ∈ window, ∀ v, PM(waistStack hr frame slots v n) < turnRadius ^ 2 / 2
  reads : ∀ n ∈ window, ∀ v, maps n v ∈ interior hr i ∧
    K.projection i (maps n v) = π₁ (waistStack hr frame slots v n) ∧
    Subsingleton (Y i(maps n v) ⟶ Y i(maps n v))

namespace WaistTube
variable {K} {i : Index (families (stable_succ hr))} (T : WaistTube K i)

local notation "M₀" => motion hr T.frame T.slots T.marked
local notation "R₀" => slice hr T.frame T.slots T.marked
local notation "Z₀" => tubePoint hr T.frame T.slots T.marked T.period

def display (n : X₁) := T.maps (R₀ n) (M₀ n)
def weight (n : X₁) := T.bump.weight (R₀ n)

def support : Set (X₁) :=
  tube hr T.frame T.slots T.period (tsupport T.bump.weight) ∩
    (R₀) ⁻¹' tsupport T.bump.weight

theorem compact : IsCompact T.support :=
  (tube_compact hr T.frame T.slots T.period T.bump.compact).inter_right
    ((isClosed_tsupport _).preimage (slice_cont hr T.frame T.slots T.marked))

theorem window_near (n : X₁) (hn : R₀ n ∈ T.window) :
    ∀ᶠ z in 𝓝 n, R₀ z ∈ T.window :=
  (slice_cont hr T.frame T.slots T.marked).continuousAt.eventually (T.isOpen.eventually_mem hn)

theorem window_at (n : X₁) (h : n ∈ T.support) : R₀ n ∈ T.window := T.bump.inside h.2

theorem display_cont (n : X₁) (hn : R₀ n ∈ T.window) : ContinuousAt T.display n :=
  (T.regular _ hn _).comp (f := fun m => (R₀ m, M₀ m))
    ((slice_cont hr T.frame T.slots T.marked).continuousAt.prodMk_nhds
      (motion_cont hr T.frame T.slots T.marked).continuousAt)

theorem display_read (n : X₁) (hn : R₀ n ∈ T.window) :
    T.display n ∈ interior hr i ∧ K.projection i (T.display n) = π₁ n ∧
    Subsingleton (Y i(T.display n) ⟶ Y i(T.display n)) ∧ PM(n) < turnRadius ^ 2 / 2 := by
  obtain ⟨h₀, h₁', h₂⟩ := T.reads _ hn (M₀ n)
  have ha := T.active _ hn (M₀ n)
  rw [slice_recover] at ha h₁'
  exact ⟨h₀, h₁', h₂, ha⟩

theorem tag_support (n : X₁) (hn : R₀ n ∈ tsupport T.bump.weight) :
    Z₀ n ∈ T.support := by
  have hk : 0 < (T.period : ℝ) := by exact_mod_cast T.positive
  refine ⟨tube_mem hr T.frame T.slots T.marked hk n hn, ?_⟩
  change R₀ (Z₀ n) ∈ tsupport T.bump.weight
  rwa [(tubePoint_read hr T.frame T.slots T.nodup T.marked T.period n).2]

theorem tag_display (n : X₁) (hn : R₀ n ∈ T.window) : T.display (Z₀ n) = T.display n := by
  obtain ⟨hv, hw⟩ := tubePoint_read hr T.frame T.slots T.nodup T.marked T.period n
  unfold display
  rw [hv, hw]
  let z := fun j => -⌊M₀ n j / T.period⌋
  have h : (fun j => deckReduce T.period (M₀ n j)) =
      M₀ n + fun j => T.period * (z j : ℝ) := by
    funext j
    simp [deckReduce, z, sub_eq_add_neg]
  rw [h]
  exact lattice_period (T.periodic _ hn) _ z

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
