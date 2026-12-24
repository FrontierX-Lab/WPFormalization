import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapSmooth

/-! Evaluation of the cut volume using only the angular primitive off the divisor. -/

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

open Filter
local notation "I₀" => Index (families (stable_succ hr))
local notation "V" => RealModel d₀

def capOpen (i : Fin n) (L : Fin n → ℝ) (a ε : ℝ) (η : (Y₀).forms 1)
    (j : I₀) (z : V) : Alt d₀ 2 :=
  (ambientForm hr i L).val.val j z +
    extDeriv (a • collisionAngular hr i ε j + η.val j) z

theorem cap_open_ae (i : Fin n) (L : Fin n → ℝ) (a ε : ℝ) (η : (Y₀).forms 1)
    (u : Pieces.Cutoff (source hr)) :
    (fun z => u.realWeight z * liouville (capOpen hr i L a ε η u.target z)) =ᵐ[volume]
      (fun z => u.realWeight z * liouville ((capForm hr i L a ε η).val.val u.target z)) := by
  filter_upwards [section_nonzero_ae hr i u.target] with z hz
  by_cases h : u.realWeight z = 0
  · rw [h, zero_mul, zero_mul]
  have hx : z ∈ (Y₀).chart u.target := u.inside (u.supported _ h)
  rw [cap_form_off hr i L a ε η hx (hz hx)]
  rfl

theorem cap_open_integrable (i : Fin n) (L : Fin n → ℝ) (a ε : ℝ) (η : (Y₀).forms 1)
    (u : Pieces.Cutoff (source hr)) :
    Integrable (fun z => u.realWeight z * liouville (capOpen hr i L a ε η u.target z)) := by
  refine Integrable.congr ?_ (cap_open_ae hr i L a ε η u).symm
  apply (integrableOn_iff_integrable_of_support_subset (s := u.realSupport) ?_).mp
  · apply ContinuousOn.integrableOn_compact u.compactReal
    apply u.smoothReal.continuous.continuousOn.mul
    apply (liouville_continuous d₀).comp_continuousOn
    exact ((capForm hr i L a ε η).val.property.1 u.target).continuousOn.mono (fun _ hz =>
      u.inside hz)
  · intro z hz
    exact u.supportReal (left_ne_zero_of_mul hz)

theorem cap_open_volume (i : Fin n) (L : Fin n → ℝ) (a ε : ℝ) (η : (Y₀).forms 1) :
    capVolume hr i L a =
      ∑ k, ∫ z, ((V₀).normalized S₀ k).realWeight z *
        liouville (capOpen hr i L a ε η ((V₀).piece k).target z) := by
  rw [cap_chart hr i L a ε η]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (integral_congr_ae (cap_open_ae hr i L a ε η ((V₀).normalized S₀ k))).symm

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
