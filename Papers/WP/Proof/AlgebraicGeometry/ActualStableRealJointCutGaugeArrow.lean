import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairSource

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

theorem source_arrow (a : Arrow S₀) {x : V} (hx : x ∈ (Y₀).overlap a) :
    ∃ b : Arrow (R₁), b.i = a.i ∧ b.j = a.j ∧ x ∈ (Z₁).overlap b ∧
      (Z₁).arrow b =ᶠ[𝓝 x] (Y₀).arrow a := by
  let z := complexify d₀ x
  have hz : z ∈ (diagram S₀).overlap a := hx
  have hi := (diagram S₀).overlapSub a hz
  have hj := (diagram S₀).mapsTo a hz
  have he : ∀ᶠ w in 𝓝 z, Nonempty ((domains hr₁).curve a.i w ⟶
      (domains hr₁).curve a.j ((diagram S₀).arrow a w)) := by
    filter_upwards [((diagram S₀).overlapOpen a).eventually_mem hz] with w hw
    exact (overlap_iff S₀ ((diagram S₀).overlapSub a hw)
      ((diagram S₀).mapsTo a hw)).mpr ⟨a,rfl,rfl,hw,rfl⟩
  obtain ⟨b,hb,hc,hu,hv⟩ := Forget.Fibre.arrow_germ_total (R₁)
    (i := a.i) (j := a.j) (f := id) analyticAt_id ((biholomorphic S₀ a).1 z hz)
    (((select hr).choose a.i).inside hi) (((select hr).choose a.j).inside hj) he
  refine ⟨b,hb,hc,hu,?_⟩
  filter_upwards [(complexify d₀).continuous.continuousAt.eventually hv] with y hy
  exact congrArg (complexify d₀).symm hy

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
