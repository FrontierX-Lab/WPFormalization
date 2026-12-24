import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalDirections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSecondVector

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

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

namespace Cycles.HorizontalPatch

variable {hr} {t : Fin n} {a : ℝ} {K : MeasuredCut hr t a} {δ : ℝ}

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x

theorem second_vector (S : Family K δ) (hT : K.atlas.Transverse hr₁) (i : J₀) {x : V}
    (hx : x ∈ unitRegion S i) {m : V → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    (hn : liouville (Ω₁ i x) ≠ 0) (ha : K.moment i x < turnRadius ^ 2 / 2)
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val ≤ 1 / 8)
    (hw' : Outside.distance (m x) w.val < δ) :
    ∃ τ : V, τ ≠ 0 ∧ fderiv ℝ (Lw m w) x τ = 0 ∧
      fderiv ℝ (K.moment i) x τ = 0 ∧ K.connection i x ![τ] = 0 ∧
      (∀ v, fderiv ℝ (Lw m w) x v = 0 → (Ω₁ i x) ![τ, v] = 0) ∧
      (∀ v, K.bending i x ![τ, v] = 0) ∧
      unitAngle S i x ![τ] = 0 ∧ ∀ v, unitBend S i x ![τ, v] = 0 := by
  obtain ⟨D,B,k,l,hc,hb,hk,hl,_⟩ := K.second_waist i hx.1.2 hm he ha w hw
  obtain ⟨τ,hτ,h₀,hΩ,ht⟩ := common_lift hr₁ B hc _ hb hn l (Lw m w)
    (EventuallyEq.of_eq hl)
  have hA : Physical.Surgery.Active hr₁ 0 t.succ (m x) := by
    unfold MeasuredCut.moment at ha
    rw [Function.comp_apply,he.self_of_nhds] at ha
    exact ha
  have hq := hT m x hm hA _ hn (K.marked_plots i hx.1.2 hm he) w hw τ hΩ
  have hv := (K.atlas.forms_near K.stable (Fin.succ_ne_zero t).symm hm hA he).self_of_nhds
  have hU := unit_horizontal S hx.2 hx.1 hn hm he w (lt_min hw' (by linarith)) hΩ
  refine ⟨τ,hτ,h₀,?_,?_,?_,?_,hU⟩
  · have hd := (ht D B l hc hb (EventuallyEq.of_eq hl)).1 k
    rw [cuff_derivative B m k (hc.differentiableAt one_ne_zero),split_length] at hd
    rw [hk.fderiv_eq,fderiv_comp x (moment_deriv k _).differentiableAt
      (hc.differentiableAt one_ne_zero),(moment_deriv k _).fderiv,
      ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.proj_apply,hd,smul_zero]
  · unfold MeasuredCut.connection
    rw [hv]
    exact hq.1
  · intro v h
    rw [hΩ,h,mul_zero,neg_zero]
  · unfold MeasuredCut.bending
    rw [hv]
    exact hq.2

end Cycles.HorizontalPatch

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
