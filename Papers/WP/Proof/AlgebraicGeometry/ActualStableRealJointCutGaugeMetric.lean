import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheets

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

theorem metric_form_eq {d : ℕ} {h k : Model d → ℝ} {z : Model d}
    (he : h =ᶠ[𝓝 z] k) : Hermitian.form h z = Hermitian.form k z := by
  have hc : (fun y => (h y : ℂ)) =ᶠ[𝓝 z] (fun y => (k y : ℂ)) :=
    he.mono fun _ h' => congrArg Complex.ofReal h'
  unfold Hermitian.form complexLineGaugeForm
  rw [hc.self_of_nhds,hc.fderiv_eq]

theorem source_domain (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i) : x ∈ (Z₁).chart i :=
  ((select hr).choose i).inside hx

theorem source_log_at (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i) :
    (B₁).localForm i x = (sourceLog hr).localForm i x := by
  have he := metric_form_eq (source_metric_germ hr i hx)
  exact congrArg (fun f => f.compContinuousLinearMap (fderiv ℝ (complexify d₀) x)) he

theorem source_curvature (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i) :
    (B₁).curvature.val i x = (sourceLog hr).curvature.val i x := by
  rw [OpenComplexLineConnection.curvature_apply _ _ (source_domain hr i hx),
    OpenComplexLineConnection.curvature_apply _ _ hx]
  have he : (B₁).localForm i =ᶠ[𝓝 x] (sourceLog hr).localForm i :=
    ((Y₀).chartOpen i).eventually_mem hx |>.mono fun _ hy => source_log_at hr i hy
  unfold realLineChernForm extDeriv
  rw [he.fderiv_eq]

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
