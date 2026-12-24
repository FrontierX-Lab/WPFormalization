import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeRegular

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

def localShift (t : Fin n) (a ε : ℝ) (η : (Y₀).forms 1) (i : J₀) (x : V) : Alt d₀ 2 :=
  -(a • (localized hr t ε).curvature.val i x) + ((Y₀).differential 1 η).val i x

theorem cap_regular (t : Fin n) (a ε : ℝ) (η : (Y₀).forms 1) (ζ : Primitive hr₁) :
    capVolume hr t 0 a =
      ∑ b, ∫ x, ((fullCover hr).normalized R₁ b).realWeight x *
        liouville ((Physical.regular hr₁ 0 ζ).val.val ((V₀).piece b).target x +
          localShift hr t a ε η ((V₀).piece b).target x) := by
  obtain ⟨ξ,hξ⟩ := source_regular hr ζ t
  rw [cap_chart hr t 0 a ε (ξ + η)]
  refine Finset.sum_congr rfl fun b _ => integral_congr_ae ?_
  filter_upwards with x
  rw [full_weight]
  by_cases h : ((V₀).normalized S₀ b).realWeight x = 0
  · rw [h,zero_mul,zero_mul]
  let u := (V₀).normalized S₀ b
  have hx : x ∈ (Y₀).chart ((V₀).piece b).target := u.inside (u.supported _ h)
  rw [hξ _ _ hx]
  refine congrArg (_ * ·) (congrArg liouville ?_)
  let i := ((V₀).piece b).target
  change (ambientForm hr t 0).val.val i x + a • (-(localized hr t ε).curvature.val i x) +
    ((Y₀).differential 1 (ξ + η)).val i x = _
  rw [map_add,smul_neg]
  change _ + (((Y₀).differential 1 ξ).val i x + ((Y₀).differential 1 η).val i x) = _
  unfold localShift
  abel

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
