import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiArrow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiPatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShiftDifference

/-! Corrected shifts agree in the limit, including multiple collisions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

theorem patch_difference_nodes (hK : ActualReflection hr₁ K.J)
    (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e)
    (hz : (sectionAt hr t).coord ((Y₀).source e) x = 0)
    (hreturn : TurnsNearAll hr t)
    (p : K.PhasePatch ((Y₀).source e)) (q : K.PhasePatch ((Y₀).target e))
    (hp : p.CenteredPatch) (hq : q.CenteredPatch) :
    Tendsto (fun y => q.shift ((Y₀).arrow e y) - p.shift y)
      (𝓝[{y | y ∈ interior hr ((Y₀).source e) ∧ y ∈ p.domain ∧ (Y₀).arrow e y ∈ q.domain}] x)
      (𝓝 0) := by
  let f := (Y₀).arrow e
  let M := {y | y ∈ interior hr ((Y₀).source e) ∧ y ∈ p.domain ∧ f y ∈ q.domain}
  have hm : ∀ᶠ y in 𝓝[M] x, y ∈ M := self_mem_nhdsWithin
  refine centering_arrow (sectionAt hr t) e x hx hz (l := 𝓝[M] x)
    (b := p.orbit) (c := q.orbit ∘ f) (B := p.shift) (D := q.shift ∘ f)
    (u := p.unit) (v := q.unit ∘ f) ?_ ?_ ?_
  · have ho := ((Y₀).overlapOpen e).eventually_mem hx
    filter_upwards [hm,ho.filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact ⟨(K.patch_turn _ p y hy.2.1 hy.1).2.1,hp y hy.2.1 hy.1,
      hq _ hy.2.2 ((interior_on_arrow hr e y hy').mp hy.1)⟩
  · have ha := K.patch_arrow_nodes hK e x hx hz hreturn p q
    filter_upwards [hm,ha.filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact hy' hy.2.1 hy.2.2 hy.1
  intro U hU
  have hc := K.patch_collapse_nodes hK _ x ((Y₀).overlapSub e hx) hz hreturn p U hU
  filter_upwards [hm,hc.filter_mono nhdsWithin_le_nhds] with y hy hy'
  exact hy' hy.2.1 hy.1

theorem shiftMean_difference_nodes (hK : ActualReflection hr₁ K.J)
    (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e)
    (hz : (sectionAt hr t).coord ((Y₀).source e) x = 0)
    (hreturn : TurnsNearAll hr t)
    (S : Finset (K.PhasePatch ((Y₀).source e))) (T : Finset (K.PhasePatch ((Y₀).target e)))
    (hS : ∀ p ∈ S, p.CenteredPatch) (hT : ∀ q ∈ T, q.CenteredPatch) :
    Tendsto (fun y => K.shiftMean T ((Y₀).arrow e y) - K.shiftMean S y)
      (𝓝[{y | y ∈ interior hr ((Y₀).source e) ∧ 0 < K.patchSum S y ∧
        0 < K.patchSum T ((Y₀).arrow e y)}] x) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : ∀ᶠ y in 𝓝 x, ∀ p ∈ S, ∀ q ∈ T, y ∈ interior hr ((Y₀).source e) →
      y ∈ p.domain → (Y₀).arrow e y ∈ q.domain →
        |q.shift ((Y₀).arrow e y) - p.shift y| ≤ ε / 2 := by
    apply (eventually_all_finset S).mpr
    intro p hp
    apply (eventually_all_finset T).mpr
    intro q hq
    have h := K.patch_difference_nodes hK e x hx hz hreturn p q (hS p hp) (hT q hq)
    have hy := Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε)
    filter_upwards [eventually_nhdsWithin_iff.mp hy] with y hy' hi hd hd'
    simpa only [Real.dist_eq,sub_zero] using (hy' ⟨hi,hd,hd'⟩).le
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hc] with y hy hm
  rw [Real.dist_eq,sub_zero]
  exact (K.shiftMean_uniform S T y _ hm.2.1 hm.2.2 _ fun p hp q hq =>
    hy p hp q hq hm.1).trans_lt (half_lt_self hε)

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
