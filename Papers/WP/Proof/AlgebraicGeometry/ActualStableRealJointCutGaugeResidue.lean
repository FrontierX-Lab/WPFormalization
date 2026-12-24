import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTransition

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

open Weak

theorem residue_weak (t : Fin n) (a ε : ℝ) (i : J₀) {x : V}
    (hx : x ∈ (Y₀).chart i) (hu : x ∈ smoothOpen hr₁ i) :
    Differentials ((-a) • collisionAngular hr t ε i)
      (a • (localized hr t ε).curvature.val i) x := by
  have hs (z : V) (hz : z ∈ (Y₀).chart i) (hw : z ∈ smoothOpen hr₁ i) :
      ContDiffAt ℝ ∞ (collisionAngular hr t ε i) z :=
    (W₀ t).angle_smooth (sectionAt hr t) (localized hr t ε) hz (section_nonzero hr t i hz hw.2)
  have he := ((Y₀).chartOpen i).eventually_mem hx
  have hu' := (smooth_open hr₁ i).eventually_mem hu
  refine (Differentials.smoothAt (a := (-a) • collisionAngular hr t ε i)
    (x := x) ?_).congr .rfl ?_
  · filter_upwards [he,hu'] with z hz hw using (hs z hz hw).const_smul (-a)
  filter_upwards [he,hu'] with z hz hw
  have hd : extDeriv (collisionAngular hr t ε i) z =
      -(localized hr t ε).curvature.val i z :=
    (W₀ t).angle_deriv (sectionAt hr t) (localized hr t ε) hz (section_nonzero hr t i hz hw.2)
  rw [extDeriv_smul,hd,Pi.smul_apply,smul_neg,neg_smul,neg_neg]

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
