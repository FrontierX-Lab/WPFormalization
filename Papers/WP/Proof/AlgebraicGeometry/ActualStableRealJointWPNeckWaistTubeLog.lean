import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeWinding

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

theorem marked_index : T.marked ∈ T.chart.indices (T.display T.marked) := by
  have h : T.weight T.marked ≠ 0 := by
    rw [weight, slice_fixed, T.bump.center.self_of_nhds]
    exact one_ne_zero
  have ht := T.weight_index T.marked h
  have he : M₀ T.marked = 0 := by funext j; simp [motion]
  rwa [tubePoint, he, show (fun j : I₁ => deckReduce T.period ((0 : A) j)) = 0 by
    funext j; simp [deckReduce_zero], waistStack_zero, slice_fixed] at ht

def LogAt (p : K.PhasePatch i) (j : I₁) (H : X₁ → (A) → ℂ) (n : X₁) : Prop :=
  (∀ v, ContinuousAt (uncurry H) (n, v) ∧ Complex.exp (H n v) = T.residual p j n v) ∧
    ∀ q ∈ T.slots, ∀ v, H n (waistShift q T.period v) = H n v

theorem residual_log (hK : ActualReflection h₁ K.J) (p : K.PhasePatch i) (j : I₁)
    (hd : ∀ n ∈ T.window, ∀ u, T.maps n u ∈ p.domain)
    (hw : ∀ q ∈ T.slots, ZeroWinding (fun r => T.residual p j T.marked (waistShift q r 0))) :
    ∃ H : X₁ → (A) → ℂ, ∀ᶠ n in 𝓝 T.marked, T.LogAt p j H n := by
  let x := T.display T.marked
  obtain ⟨m, h₀, hm, he⟩ := T.display_branch x T.marked T.marked_index
  obtain ⟨hx, _, hf, ha⟩ := T.display_read T.marked (by rw [slice_fixed]; exact T.marked_mem)
  have ha' : PM(m x) < turnRadius ^ 2 / 2 := h₀.symm ▸ ha
  obtain ⟨r, hr₀, _, hr'⟩ := mark_section K hK i hx hf hm (he.mono fun _ hy => hy.2.2) ha'
  rw [h₀] at hr₀ hr'
  have ht : Tendsto r (𝓝 T.marked) (𝓝 x) := by
    simpa only [hr₀] using hr'.self_of_nhds.1.tendsto
  let w := fun y => T.residual p j (m y)
  have hm' := hm.continuous.eventually (T.isOpen.eventually_mem
    (show m x ∈ T.window by rw [h₀]; exact T.marked_mem))
  have hs : ∀ᶠ y in 𝓝 x, ∀ v, ContDiffAt ℝ 1 (uncurry w) (y, v) ∧ w y v ≠ 0 := by
    filter_upwards [hm', represented_near (hr := hr) hm] with y hy hy'
    exact T.residual_smooth p j hy' hy hd
  obtain ⟨H, hc, he', _⟩ := waist_log hs
  have hp : ∀ᶠ y in 𝓝 x, ∀ q ∈ T.slots, ∀ v, w y (waistShift q T.period v) = w y v :=
    hm'.mono fun _ hy q _ => T.residual_period p j _ hy q
  have hZ : ∀ q ∈ T.slots, ZeroWinding (fun r => w x (waistShift q r 0)) := by
    unfold w
    rw [h₀]
    exact hw
  have hg := log_period_near T.slots hc he' T.positive hp hZ
  refine ⟨fun n => H (r n), ?_⟩
  filter_upwards [hr', ht.eventually (he'.and hg)] with n hn hh
  refine ⟨fun v => ⟨hc.continuousAt.comp (f := fun a : X₁ × (A) => (r a.1, a.2))
    ((hn.1.comp continuousAt_fst).prodMk_nhds continuousAt_snd), ?_⟩, hh.2⟩
  rw [hh.1, show w (r n) = T.residual p j n by unfold w; rw [hn.2]]

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
