import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskReadGerm

/-! Matching an active parameter with a disk gives a local oriented coordinate readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr


local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀





local notation "q" => complexify (WP.dimension g (n + 1))
local notation "H" => Clutch.Contract.stableSystem hr


variable (i : Fin (finite hr).choose) (j : Fin (finite_base hr).choose)
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
local notation "F₀" => MarkedMap.map (markedProjection hr)


local notation "A" => sheets hr i j

variable (x : RealModel (WP.dimension g n))


local notation "B₀" =>
  Pieces.curve (domains hr) (Cutoff.target Dst) (complexify (WP.dimension g n) x)
local notation "G₀" => forget hr
local notation "I₀" => Cutoff.target Src

variable (l : (sheets hr i j).Item) {w z : RealModel 1}


open Metric

variable (D : Forget.Fibre.Patch (forget hr) (targetCurve hr j x))
    [Smooth (targetCurve hr j x).prestable.projection]

theorem trace_read (hw : w ∈ (A).active x l) {v : ℂ} (hv : v ∈ ball 0 D.disk.r)
    (hy : D.disk.point v = position hr i j x ⟨(l, w), hw⟩) :
    ∃ (b : Model (WP.dimension g (n + 1)) → ℂ) (a : Arrow S₀),
      a.i = D.i ∧ a.j = I₀ ∧ b (traceChart hr i j x l w) = v ∧
      ∀ᶠ t in 𝓝 w, let y := traceChart hr i j x l t
        AnalyticAt ℂ b y ∧ b y ∈ ball 0 D.disk.r ∧ D.a (b y) ∈ a.branch.change.source ∧
        a.branch.change (D.a (b y)) = y ∧
        ∀ ht : t ∈ (A).active x l, D.disk.point (b y) = position hr i j x ⟨(l, t), ht⟩ := by
  obtain ⟨b,a,hb,hv',hi,hj,hs,he⟩ := (G₀).read_germ hr D₀ (atlas hr) (atlas hr₁) I₀
    (traceChart_mem hr i j x l hw) (traceIso hr i j x l hw) S₀ D hv hy
  refine ⟨b,a,hi,hj,hv',?_⟩
  have hc := traceChart_continuous hr i j x l hw
  have ht := hb.continuousAt.comp hc
  have hvb : Tendsto (b ∘ traceChart hr i j x l) (𝓝 w) (𝓝 v) := hv' ▸ ht
  have htc := D.smooth.continuous.continuousAt.tendsto.comp hvb
  have hq := ((source hr) I₀).coordinates.isOpen.eventually_mem (traceChart_mem hr i j x l hw)
  filter_upwards [hc.eventually hb.eventually_analyticAt,hvb.eventually
    (isOpen_ball.eventually_mem hv),htc.eventually (a.branch.change.open_source.eventually_mem hs),
    hc.eventually he,hc.eventually hq,traceChart_constant hr i j x l hw] with t ht' hv'' h₁ h₂ h₃ h₄
  obtain ⟨ha,he'⟩ := h₂ h₃ h₄
  refine ⟨ht',hv'',h₁,he',fun ht => ?_⟩
  rw [trace_position hr i j x l hw ht]
  exact ha.symm
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
