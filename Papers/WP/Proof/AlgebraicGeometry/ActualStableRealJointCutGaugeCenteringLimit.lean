import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeCenteredPatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleOffsetLimit

/-! The angular re-centering error vanishes on collapsing orbits. -/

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

theorem centering_limit {X I : Type} [TopologicalSpace X] {x : X} {l : Filter I}
    {z : X → ℂ} {a : I → X} {b : I → ℝ → X} {D : I → ℝ} {w : I → ℂ}
    (hz : ContinuousAt z x) (hn : z x = 0)
    (hb : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ s, b i s ∈ U)
    (h : ∀ᶠ i in l, Centering (b i) z (a i) (D i) (w i)) :
    ∃ B : I → ℝ, (∀ᶠ i in l, Centered (b i) z (B i)) ∧
      Tendsto (fun i => D i - B i) l (𝓝 0) := by
  let T (i : I) (B : ℝ) := Centered (b i) z B ∧ ‖unitPhase (z (a i)) B‖ = 1 ∧
    D i = realCorrection (z (a i)) B (w i) ∧
    ∀ d : ℝ, (∀ r, ‖z (b i r)‖ ≤ d) → ‖w i - unitPhase (z (a i)) B‖ ≤ 2 * d
  let B (i : I) := Classical.epsilon (T i)
  have hB : ∀ᶠ i in l, T i (B i) := h.mono fun i hi => Classical.epsilon_spec hi
  refine ⟨B,hB.mono fun i hi => hi.1,?_⟩
  have hw : Tendsto (fun i => w i - unitPhase (z (a i)) (B i)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh : ∀ᶠ y in 𝓝 x, ‖z y‖ < ε / 3 :=
      hz.norm.eventually (gt_mem_nhds (by simp only [hn,norm_zero]; positivity))
    filter_upwards [hB,hb _ hh] with i hi hi'
    rw [dist_zero_right]
    exact (hi.2.2.2 (ε / 3) (fun r => (hi' r).le)).trans_lt (by linarith)
  have hc := realCorrection_tendsto (z := z ∘ a) (B := B) (w := w)
    (hB.mono fun i hi => hi.2.1) hw
  apply hc.congr'
  filter_upwards [hB] with i hi
  exact congrArg (fun v => v - B i) hi.2.2.1.symm

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
