import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeSmooth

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

namespace PhaseData
variable {T} {p : K.PhasePatch i} {δ : ℝ} (P : T.PhaseData p δ)
local notation "L₀" => P.logarithm

local notation "Ω₁" x:max => K.N.metrics.curvature 0 i x
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

theorem shift_branch {x : E} {m : E → X₁} {n : X₁} (h : T.IsBranch x n m) :
    ∀ᶠ y in 𝓝 x, unitPhase ((sectionAt hr t).coord i y) (P.shift m y) =
      unitPhase (Complex.exp (L₀ (R₀ (m y)) 0)) 0 * wave (M₀ (m y) P.primary) := by
  filter_upwards [h.2.2] with y hy
  have he := P.shift_phase (m y) hy.1
  rwa [hy.2.1] at he

set_option maxHeartbeats 750000 in
-- The marked path tests the same corrected phase in every slot of the torus.
theorem shift_speed {x τ : E} {m : E → X₁} {n : X₁} (h : T.IsBranch x n m)
    (hx : x ∈ interior hr i) (hn : liouville (Ω₁ x) ≠ 0)
    (j : I₁) (hj : j ∈ T.slots)
    (ht : StackSpeed (hr := hr) (D := T.pants) m x (Ω₁ x) j τ) :
    liftedAngle hr t i (P.shift m) x ![τ] = if j = P.primary then 1 else 0 := by
  have he := h.2.2.mono fun _ hy => hy.2.2
  obtain ⟨G, hg, hg'⟩ := K.marked_plots i hx.2 h.2.1 he 1 T.pants T.frame
  let M := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  have hv : BorderedWP.move (P₁) 0 M 1 ∘ m = m := funext fun _ => M.action.one_smul _
  rw [hv] at hg hg'
  obtain ⟨c, hc₀, hc', hmc⟩ := waist_path (hr := hr) G hg _ hg' hn j ht
  have hc : Tendsto c (𝓝 0) (𝓝 x) := hc₀ ▸ hc'.continuousAt.tendsto
  let f := fun y => unitPhase ((sectionAt hr t).coord i y) (P.shift m y)
  have hr' : ∀ᶠ r in 𝓝 (0 : ℝ), f (c r) = f x * wave ((waistShift j r 0) P.primary) := by
    filter_upwards [hmc, hc.eventually (P.shift_branch h)] with r hr' hy
    have hu : ∀ q ∉ T.slots, (waistShift j r (0 : A)) q = 0 := by
      intro q hq
      have hq' : q ≠ j := fun hh => hq (hh.symm ▸ hj)
      simp [waistShift, hq']
    obtain ⟨hm', hs⟩ := slice_stack hr T.frame T.slots T.nodup T.marked (m x) _ hu
    rw [waistStack_single hr T.frame T.slots T.nodup _ j hj,
      ← waistTurn_change G T.frame, ← hr'] at hm' hs
    unfold f
    rw [hy, (P.shift_branch h).self_of_nhds, hm', hs, Pi.add_apply, wave_add, mul_assoc]
  have hz : ContDiffAt ℝ 1 ((sectionAt hr t).coord i) x :=
    (((sectionAt hr t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx.1)).of_le (by simp)
  have hne := section_nonzero hr t i hx.1 hx.2.2
  by_cases he' : j = P.primary
  · rw [ite_eq_left he']
    apply phase_speed hz hne (P.shift_regular h).continuousAt (P.phase_regular h hx) hc₀ hc'
    filter_upwards [hr'] with r hy
    simpa only [f, he', waistShift, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, zero_add,
      wave] using hy
  rw [ite_eq_right he']
  apply phase_stationary hz hne (P.shift_regular h) hc₀ hc'
  filter_upwards [hr'] with r hy
  simpa [f, waistShift, Ne.symm he', wave] using hy

end PhaseData

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
