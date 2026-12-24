import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeArrow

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

def limitForm (η : (Z₁).forms 1) : (Y₀).forms 1 := by
  refine ⟨fun i => ((Y₀).chart i).indicator (η.val i),?_,?_,?_⟩
  · intro i
    exact ((η.property.1 i).mono (fun _ hx => source_domain hr i hx)).congr
      (fun _ hx => Set.indicator_of_mem hx _)
  · intro i x hx
    exact Set.indicator_of_notMem hx _
  intro a x hx
  dsimp only
  rw [Set.indicator_of_mem ((Y₀).overlapSub a hx),Set.indicator_of_mem ((Y₀).mapsTo a hx)]
  obtain ⟨b,hi,hj,hb,he⟩ := source_arrow hr a hx
  have hc := η.property.2.2 b x hb
  change η.val b.i x = (η.val b.j ((Z₁).arrow b x)).compContinuousLinearMap
    (fderiv ℝ ((Z₁).arrow b) x) at hc
  rw [hi,hj,he.self_of_nhds,he.fderiv_eq] at hc
  exact hc

theorem limitForm_deriv (η : (Z₁).forms 1) (i : J₀) {x : V} (hx : x ∈ (Y₀).chart i) :
    ((Y₀).differential 1 (limitForm hr η)).val i x =
      ((Z₁).differential 1 η).val i x := by
  have he : (limitForm hr η).val i =ᶠ[𝓝 x] η.val i :=
    ((Y₀).chartOpen i).eventually_mem hx |>.mono fun _ hy => Set.indicator_of_mem hy _
  rw [(Y₀).differential_apply _ i hx, (Z₁).differential_apply _ i (source_domain hr i hx)]
  unfold extDeriv
  rw [he.fderiv_eq]

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
