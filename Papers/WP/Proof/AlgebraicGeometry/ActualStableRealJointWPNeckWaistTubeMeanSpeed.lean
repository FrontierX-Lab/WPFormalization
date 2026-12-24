import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeMean
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistAggregate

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

theorem mean_speed {x τ : E} (hx : x ∈ interior hr i) (hm : T.mass x ≠ 0)
    (hn : liouville (Ω₁ x) ≠ 0) (b : ℝ)
    (h : ∀ (m : E → X₁) (n : X₁), n ∈ T.support → T.IsBranch x n m →
      ∃ j ∈ T.slots, StackSpeed (hr := hr) (D := T.pants) m x (Ω₁ x) j τ ∧
        (if j = P.primary then (1 : ℝ) else 0) = b) :
    liftedAngle hr t i P.mean x ![τ] = b := by
  obtain ⟨s, hs, he⟩ := P.expansion x
  rw [liftedAngle_eq hr t i _ 0 hx (P.mean_regular hm)]
  rw [← eq_sub_iff_add_eq']
  apply aggregate_speed (T.chart.indices x) (w := fun n => T.weight ∘ s.lift n)
    (f := fun n => P.shift (s.lift n)) hm he
      (fun n hn => T.weight_regular (hs n hn).2.1) (fun n hn => P.shift_regular (hs n hn))
  intro n hn'
  have hh := hs n hn'
  obtain ⟨j, hj, ht, hb⟩ := h _ n ((T.chart.mem_indices _ _).mp hn').1 hh
  have hα := P.shift_speed hh hx hn j hj ht
  rw [liftedAngle_eq hr t i _ 0 hx (P.shift_regular hh), hb] at hα
  exact ⟨T.weight_speed hh.2.1 (hh.2.2.mono fun _ hy => hy.2.2) hx.2 hn j hj ht,
    eq_sub_of_add_eq' hα⟩

theorem mean_primary {x τ : E} (hx : x ∈ interior hr i) (hm : T.mass x ≠ 0)
    (hn : liouville (Ω₁ x) ≠ 0)
    (ht : ∀ z, (Ω₁ x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    liftedAngle hr t i P.mean x ![τ] = 1 := by
  apply P.mean_speed hx hm hn
  intro m n h hn'
  refine ⟨P.primary, P.mem, primary_speed K i hn'.2.1 (hn'.2.2.mono fun _ hy => hy.2.2)
    T.frame P.based ?_ ht, ite_eq_left rfl⟩
  rw [hn'.1]
  exact P.small n h

theorem mean_secondary {x τ : E} (hx : x ∈ interior hr i) (hm₀ : T.mass x ≠ 0)
    (hn : liouville (Ω₁ x) ≠ 0)
    {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < min δ (1 / 2))
    (ht : ∀ z, (Ω₁ x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) :
    liftedAngle hr t i P.mean x ![τ] = 0 := by
  apply P.mean_speed hx hm₀ hn
  intro m' n hs hm'
  have ho := (he.and hm'.2.2).mono fun _ hy => hy.1.symm.trans hy.2.2.2
  obtain ⟨v, hv, hd⟩ := distance_match (hr := hr) hm hm'.2.1 ho w (lt_min_iff.mp hw).2
  have hs' : m' x ∈ T.support := by rwa [hm'.1]
  obtain ⟨q, hq, hq', heq⟩ := P.listing _ hs' v (hv.trans_lt (lt_min_iff.mp hw).1)
  have h₀ : (Lw m' v) = cuff T.pants q ∘ m' := by
    funext y
    rw [← heq, Outside.distance_cuff]
    rfl
  refine ⟨q, hq, ?_, ite_eq_right hq'⟩
  intro z
  rw [ht, ← hv, ← hd, h₀, ← heq, Outside.distance_cuff]

end PhaseData

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
