import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngle

/-! Cutoff classes on the complement of the actual exceptional divisor. -/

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

open Collision

local notation "I₀" => Index (families (stable_succ hr))
local notation "V" => RealModel d₀

def collisionAngular (i : Fin n) (ε : ℝ) (j : Index (families (stable_succ hr))) :
    V → Alt d₀ 1 :=
  Weight.angle (sectionAt hr i) (localized hr i ε) j

theorem collisionAngular_zero (i : Fin n) {ε : ℝ} (he : 0 < ε) {j : I₀} {x : V}
    (h : ε / 2 < (W₀ i).squared (sectionAt hr i) j x) : collisionAngular hr i ε j x = 0 :=
  (W₀ i).angle_zero (sectionAt hr i) (E₀ i) he h

theorem collisionAngular_overlap (i : Fin n) (ε : ℝ) (e : Arrow S₀) {x : V}
    (hx : x ∈ (Y₀).overlap e) (hs : (sectionAt hr i).coord ((Y₀).source e) x ≠ 0) :
    collisionAngular hr i ε ((Y₀).source e) x =
      (collisionAngular hr i ε ((Y₀).target e) ((Y₀).arrow e x)).compContinuousLinearMap
        (fderiv ℝ ((Y₀).arrow e) x) :=
  (W₀ i).angle_overlap (sectionAt hr i) (localized hr i ε) e hx hs

theorem cap_form_off (i : Fin n) (L : Fin n → ℝ) (a ε : ℝ) (η : (Y₀).forms 1)
    {j : I₀} {x : V} (hx : x ∈ (Y₀).chart j) (hs : (sectionAt hr i).coord j x ≠ 0) :
    (capForm hr i L a ε η).val.val j x =
      (ambientForm hr i L).val.val j x +
        extDeriv (a • collisionAngular hr i ε j + η.val j) x := by
  have h : DifferentiableAt ℝ (collisionAngular hr i ε j) x :=
    ((W₀ i).angle_smooth (sectionAt hr i) (localized hr i ε) hx hs).differentiableAt (by simp)
  have hd : extDeriv (collisionAngular hr i ε j) x =
      -(localized hr i ε).curvature.val j x :=
    (W₀ i).angle_deriv (sectionAt hr i) (localized hr i ε) hx hs
  have hη := ((η.property.1 j).contDiffAt (((Y₀).chartOpen j).mem_nhds hx)).differentiableAt
    (by simp)
  rw [extDeriv_add (h.const_smul a) hη, extDeriv_smul, hd, ← add_assoc,
    ← (Y₀).differential_apply η j hx]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
