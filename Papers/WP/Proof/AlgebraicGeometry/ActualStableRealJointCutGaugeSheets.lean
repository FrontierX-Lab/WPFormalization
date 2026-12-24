import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegular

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

theorem source_metric (i : J₀) {z : Model d₀} (hz : z ∈ (source hr i).coordinates.domain) :
    (fullCover hr).cutoffs.detNormSq R₁ (frames hr₁) i z =
      (V₀).cutoffs.detNormSq S₀ (logFrames hr) i z := by
  refine finsum_congr fun b => ?_
  rw [detTrace_sheets R₁ _ _ (((select hr).choose i).inside hz),
    detTrace_sheets S₀ _ _ hz]
  rfl

theorem source_metric_germ (i : J₀) {z : Model d₀}
    (hz : z ∈ (source hr i).coordinates.domain) :
    (fullCover hr).cutoffs.detNormSq R₁ (frames hr₁) i =ᶠ[𝓝 z]
      (V₀).cutoffs.detNormSq S₀ (logFrames hr) i :=
  (source hr i).coordinates.isOpen.eventually_mem hz |>.mono fun _ ht => source_metric hr i ht

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
