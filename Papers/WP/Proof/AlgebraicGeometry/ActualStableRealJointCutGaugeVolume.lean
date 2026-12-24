import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeInterior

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

open Physical.SmoothCurves Physical.Boundary Weak


theorem regularPart_eq (N : Scalar hr₁ 0) (t : Fin n) (a ε : ℝ) (i : J₀) (x : V) :
    regularPart hr N t a ε i x = N.metrics.curvature 0 i x + localShift hr t a ε 0 i x := by
  simp only [regularPart,Pi.add_apply,localShift,map_zero,neg_smul]
  change _ = _ + (_ + (0 : Alt d₀ 2))
  rw [add_zero]
  rfl

theorem regularPart_integrable (N : Scalar hr₁ 0) (H : Height hr₁)
    (h : BoundedChart hr N H) (t : Fin n) (a ε : ℝ) (b : Fin (finite hr).choose) :
    Integrable (fun x => ((V₀).normalized S₀ b).realWeight x *
      liouville (regularPart hr N t a ε ((V₀).piece b).target x)) := by
  have ht := (mixed_limit N H _ (h b) _ (local_continuous hr t a ε 0 b)).1
  simp_rw [regularPart_eq]
  simp_rw [full_weight] at ht
  exact ht

theorem regularPart_mass (N : Scalar hr₁ 0) (H : Height hr₁)
    (h : BoundedChart hr N H) (t : Fin n) (a ε : ℝ) :
    (∑ b, ∫ x, ((V₀).normalized S₀ b).realWeight x *
      liouville (regularPart hr N t a ε ((V₀).piece b).target x)) = capVolume hr t 0 a := by
  simp_rw [regularPart_eq]
  exact (cap_physical hr N H h t a ε 0).symm

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
