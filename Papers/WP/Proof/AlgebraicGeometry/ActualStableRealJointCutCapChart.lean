import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapForm

/-! Evaluation of the capped power by the normalized Liouville densities on the source charts. -/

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

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
private theorem cover_liouville {ι : Type} {g n d : ℕ} {Y : ι → Family g n}
    {P : Pieces Y d} (R : P.Pairs) {m : ℕ} (U : P.FiniteCover m)
    (Ω : (realDiagram R).closedForms 2) :
    (realDiagram R).integrateEven d (U.pair R)
      ((realDiagram R).evenCohomologyClass 1 Ω ^ d) / d.factorial =
      ∑ k, ∫ z, (U.normalized R k).realWeight z *
        liouville (Ω.val.val (U.piece k).target z) := by
  rw [class_pow_integral, FiniteCover.pair_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : (U.normalized R k).realWeight z = 0
  · rw [hz, zero_mul, zero_mul, zero_div]
  let i := (U.normalized R k).target
  have h : z ∈ (realDiagram R).chart i :=
    (U.normalized R k).inside ((U.normalized R k).supported _ hz)
  have he (r : ℕ) : ((realDiagram R).symplecticPower Ω r).val.val i z =
      power (Ω.val.val i z) r := by
    induction r with
    | zero => exact (realDiagram R).wedgeUnit_apply i h
    | succ r ih => rw [symplecticPower, closedWedge_val, wedge_apply, ih, power]
  rw [he, mul_div_assoc]
  rfl

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
theorem cap_chart (i : Fin n) (L : Fin n → ℝ) (a ε : ℝ) (η : (Y₀).forms 1) :
    capVolume hr i L a =
      ∑ k, ∫ z, ((V₀).normalized S₀ k).realWeight z *
        liouville ((capForm hr i L a ε η).val.val ((V₀).piece k).target z) := by
  refine Eq.trans ?_ (cover_liouville S₀ V₀ (capForm hr i L a ε η))
  rw [cap_form_class, capVolume]
  exact congrArg (fun d : ℕ => IC (capClass hr i L a ^ d) / d.factorial)
    (Collision.dimension_succ hr).symm

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
