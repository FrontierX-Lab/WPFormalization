import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeSections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBranchExpansion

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

theorem mass_expansion (x : E) :
    ∃ s : T.chart.Sections x, (∀ n ∈ T.chart.indices x, T.IsBranch x n (s.lift n)) ∧
      ∀ᶠ y in 𝓝 x, T.mass y = ∑ n ∈ T.chart.indices x, T.weight (s.lift n y) := by
  obtain ⟨s, hs⟩ := T.sections x
  refine ⟨s, hs, T.chart.trace_expand _ _ _ ?_⟩
  intro n hn
  filter_upwards [(hs n hn).2.2] with y hy
  refine ⟨T.weight_invariant _, fun h => ?_⟩
  have h₀ := T.weight_index _ h
  rw [hy.2.1] at h₀
  exact h₀

theorem weight_regular {x : E} {m : E → X₁} (hm : Represented m x) :
    ContDiffAt ℝ 1 (T.weight ∘ m) x :=
  T.bump.regular (slice_represented hr T.frame T.slots T.marked hm)

theorem mass_regular : ContDiff ℝ 1 T.mass := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨s, hs, h⟩ := T.mass_expansion x
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  exact ContDiffAt.sum fun n hn => T.weight_regular (hs n hn).2.1

theorem mass_speed {x τ : E}
    (h : ∀ m : E → X₁, Represented m x → (∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y)) →
      m x ∈ T.support → fderiv ℝ (T.weight ∘ m) x τ = 0) :
    fderiv ℝ T.mass x τ = 0 := by
  obtain ⟨s, hs, h'⟩ := T.mass_expansion x
  have hd : HasFDerivAt (fun y => ∑ n ∈ T.chart.indices x, T.weight (s.lift n y))
      (∑ n ∈ T.chart.indices x, fderiv ℝ (T.weight ∘ s.lift n) x) x :=
    HasFDerivAt.fun_sum fun n hn =>
      ((T.weight_regular (hs n hn).2.1).differentiableAt one_ne_zero).hasFDerivAt
  rw [EventuallyEq.fderiv_eq h', hd.fderiv, _root_.sum_apply]
  refine Finset.sum_eq_zero fun n hn =>
    h _ (hs n hn).2.1 ((hs n hn).2.2.mono fun _ hy => hy.2.2) ?_
  rw [(hs n hn).1]
  exact ((T.chart.mem_indices _ _).mp hn).1

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
