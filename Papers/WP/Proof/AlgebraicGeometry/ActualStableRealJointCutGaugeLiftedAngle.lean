import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleClosed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutResidue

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

open Physical.Weak

def liftedAngle (t : Fin n) (i : J₀) (B : V → ℝ) :=
  Cycles.corrected ((sectionAt hr t).coord i) B

theorem liftedAngle_eq (t : Fin n) (i : J₀) (B : V → ℝ) (ε : ℝ)
    {x : V} (hx : x ∈ interior hr i) (hB : ContDiffAt ℝ 1 B x) (v : V) :
    liftedAngle hr t i B x ![v] =
      collisionAngular hr t ε i x ![v] +
      realChernCoefficient ((localized hr t ε).localForm i x ![v]) + fderiv ℝ B x v := by
  have hn := section_nonzero hr t i hx.1 hx.2.2
  have hz := ((sectionAt hr t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx.1)
  rw [liftedAngle,Cycles.corrected_apply (hz.of_le (by simp)) hn hB,
    collisionAngular,Collision.Weight.angle_apply _ _ hx.1 hn,sub_add_cancel]

theorem liftedAngle_closed (t : Fin n) (i : J₀) (B : V → ℝ) {x : V}
    (hx : x ∈ interior hr i) (hB : ContDiffAt ℝ 1 B x) :
    Differentials (liftedAngle hr t i B) 0 x := by
  have hn := section_nonzero hr t i hx.1 hx.2.2
  have hz := ((sectionAt hr t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx.1)
  exact Cycles.corrected_closed (hz.of_le (by simp)) hn hB

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
