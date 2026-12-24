import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeTurn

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

def shiftMass (n : X₁) : ℝ := T.weight n * (p.shift (T.display n) + P.offset n)
def total : E → ℝ := T.chart.trace P.shiftMass
def mean (y : E) := P.total y / T.mass y

theorem expansion (x : E) :
    ∃ s : T.chart.Sections x, (∀ n ∈ T.chart.indices x, T.IsBranch x n (s.lift n)) ∧
      ∀ᶠ y in 𝓝 x, T.mass y = ∑ n ∈ T.chart.indices x, T.weight (s.lift n y) ∧
        P.total y = ∑ n ∈ T.chart.indices x, T.weight (s.lift n y) * P.shift (s.lift n) y := by
  obtain ⟨s, hs, hm⟩ := T.mass_expansion x
  have he : ∀ᶠ y in 𝓝 x, P.total y = ∑ n ∈ T.chart.indices x, P.shiftMass (s.lift n y) := by
    apply T.chart.trace_expand
    intro n hn
    filter_upwards [(hs n hn).2.2] with y hy
    constructor
    · change P.shiftMass (Z₀ (s.lift n y)) = _
      rw [shiftMass, T.weight_invariant, T.tag_display _ hy.1, P.offset_tag _ hy.1]
      rfl
    intro h
    have h₀ := T.weight_index _ (left_ne_zero_of_mul h)
    rw [hy.2.1] at h₀
    exact h₀
  refine ⟨s, hs, ?_⟩
  have hu : ∀ᶠ y in 𝓝 x, ∀ n ∈ T.chart.indices x, T.display (s.lift n y) = y :=
    (eventually_all_finset _).mpr fun n hn => (hs n hn).2.2.mono fun _ hy => hy.2.1
  filter_upwards [hm, he, hu] with y hy hy' ht
  exact ⟨hy, hy'.trans (Finset.sum_congr rfl fun n hn => by rw [shiftMass, ht n hn, shift])⟩

theorem mean_regular {x : E} (hm : T.mass x ≠ 0) : ContDiffAt ℝ 1 P.mean x := by
  obtain ⟨s, hs, h⟩ := P.expansion x
  have ht : ContDiffAt ℝ 1 P.total x := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (h.mono fun _ hy => hy.2)
    exact ContDiffAt.sum fun n hn =>
      (T.weight_regular (hs n hn).2.1).mul (P.shift_regular (hs n hn))
  exact ht.div T.mass_regular.contDiffAt hm

end PhaseData

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
