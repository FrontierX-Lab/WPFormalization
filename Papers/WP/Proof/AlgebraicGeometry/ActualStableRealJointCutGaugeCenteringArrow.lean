import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeCenteringLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFrameArrow

/-! Centered shifts in two frames agree at the limit of a collapsing orbit. -/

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

theorem centering_arrow {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {L : OpenComplexLineFrames C}
    (σ : OpenLineSection L) (e : A) (x : E) (hx : x ∈ C.overlap e)
    (hz : σ.coord (C.source e) x = 0)
    {l : Filter E} {b c : E → ℝ → E} {B D : E → ℝ} {u v : E → ℂ}
    (h : ∀ᶠ i in l, Continuous (b i) ∧
      Centering (b i) (σ.coord (C.source e)) i (B i) (u i) ∧
      Centering (c i) (σ.coord (C.target e)) (C.arrow e i) (D i) (v i))
    (he : ∀ᶠ i in l, ∀ s, c i s = C.arrow e (b i s))
    (hb : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ s, b i s ∈ U) :
    Tendsto (fun i => D i - B i) l (𝓝 0) := by
  have h₁ := (σ.smooth _).continuousOn.continuousAt
    ((C.chartOpen _).mem_nhds (C.overlapSub e hx))
  have h₂ := (σ.smooth _).continuousOn.continuousAt
    ((C.chartOpen _).mem_nhds (C.mapsTo e hx))
  have h₃ := (C.smooth e).continuousOn.continuousAt ((C.overlapOpen e).mem_nhds hx)
  have hz' : σ.coord (C.target e) (C.arrow e x) = 0 := by
    rw [← σ.transform e x hx,hz,mul_zero]
  have hc : ∀ U ∈ 𝓝 (C.arrow e x), ∀ᶠ i in l, ∀ s, c i s ∈ U := by
    intro U hU
    filter_upwards [he,hb _ (h₃ hU)] with i hi hi' s
    rw [hi s]
    exact hi' s
  obtain ⟨B',hB,hb'⟩ := centering_limit (a := id) (D := B) (w := u)
    h₁ hz hb (h.mono fun _ hi => hi.2.1)
  obtain ⟨D',hD,hd'⟩ := centering_limit (a := C.arrow e) (D := D) (w := v)
    h₂ hz' hc (h.mono fun _ hi => hi.2.2)
  have ha := centered_tendsto_arrow σ e x hx (B := B') (D := D')
    ((h.mono fun _ hi => hi.1).and (hB.and hD)) he hb
  have hm := (hd'.add ha).sub hb'
  rw [zero_add,sub_zero] at hm
  refine hm.congr' (Eventually.of_forall fun _ => ?_)
  ring

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
