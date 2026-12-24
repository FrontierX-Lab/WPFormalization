import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhaseWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeAllPlots
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeLiftedAngle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleSpeed

/-! The phase, local correction and weight are continuously differentiable. -/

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

variable {U : Set (RealModel (WP.dimension g (n + 1)))}
  {v B : RealModel (WP.dimension g (n + 1)) → ℝ}
  {b : RealModel (WP.dimension g (n + 1)) → ℝ → RealModel (WP.dimension g (n + 1))}
  {w : RealModel (WP.dimension g (n + 1)) → ℂ}
  {x τ : RealModel (WP.dimension g (n + 1))}

theorem regular_read_at (i : J₀) (hx : x ∈ interior hr i)
    (hw : RegularRead hr (K.projection i) w x) : ContDiffAt ℝ 1 w x := by
  obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.2
  exact hw id rfl continuousAt_id m (represented_plot hr hm) (he.mono fun _ h => h.symm)

theorem weight_regular (i : J₀) (hx : x ∈ interior hr i)
    (hv : RegularRead hr (K.projection i) (fun y => (v y : ℂ)) x) : ContDiffAt ℝ 1 v x := by
  exact Complex.reCLM.contDiff.contDiffAt.comp x (K.regular_read_at i hx hv)

theorem phase_regular (i : J₀) (hx : x ∈ interior hr i)
    (h : K.PhaseAt i U v b B w x) : ContDiffAt ℝ 1 w x :=
  K.regular_read_at i hx h.2.2.2.2.1

theorem phase_smooth_at (i : J₀) (hx : x ∈ interior hr i)
    (h : ∀ᶠ y in 𝓝 x, K.PhaseAt i U v b B w y) :
    ContDiffAt ℝ 1 (fun y => unitPhase ((sectionAt hr t).coord i y) (B y)) x :=
  (K.phase_regular i hx h.self_of_nhds).congr_of_eventuallyEq (h.mono fun _ hy => hy.2.2.1)

theorem phase_correction (i : J₀) (hx : x ∈ interior hr i)
    (h : ∀ᶠ y in 𝓝 x, K.PhaseAt i U v b B w y) : ContDiffAt ℝ 1 B x := by
  have hne := section_nonzero hr t i hx.1 hx.2.2
  have hz := ((sectionAt hr t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx.1)
  exact Cycles.phase_smooth (hz.of_le (by simp)) hne h.self_of_nhds.2.1
    (K.phase_smooth_at i hx h)


end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
