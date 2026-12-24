import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapZero

/-! The normalized volume after cutting off one pair, expressed in the original volume
  polynomial. -/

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

private theorem ambient_update {B : Type} [CommRing B] [Algebra ℝ B]
    (i : Fin n) (L : Fin n → ℝ) (m : B) (q : Fin n → B) (t : ℝ) :
    pairAmbient i (Function.update L i t) m q = pairAmbient i L m q := by
  unfold pairAmbient
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
theorem cap_update (i : Fin n) (L : Fin n → ℝ) (t : ℝ) :
    capVolume hr i (Function.update L i t) = capVolume hr i L := by
  have hu : uncappedClass hr i (Function.update L i t) = uncappedClass hr i L :=
    @ambient_update n _ (Y₀).evenCohomologyCommRing (Y₀).evenCohomologyAlgebra
      i L (sourceLog hr).inEvenRing (fun j => (C₀ j.succ).inEvenRing) t
  funext s
  rw [capVolume, capVolume, capClass, capClass, hu]

theorem cap_length_at (i : Fin n) (L : Fin n → ℝ) (a : ℝ) :
    HasDerivAt (fun s : ℝ => capVolume hr i L (s ^ 2 / 2))
      (-(a * boundaryValue g n (Function.update L i a))) a := by
  simpa only [cap_update, Function.update_self] using
    cap_length_deriv hr i (Function.update L i a)

theorem cap_length_integral (i : Fin n) (L : Fin n → ℝ) (a : ℝ) :
    capVolume hr i L (a ^ 2 / 2) = boundaryValue g (n + 1) (openedLengths i L) -
      ∫ t in (0 : ℝ)..a, t * boundaryValue g n (Function.update L i t) := by
  have hu (j : Fin n) : Continuous (fun t : ℝ => Function.update L i t j) := by
    by_cases h : j = i
    · simp only [h, Function.update_self]
      exact continuous_id
    · simp only [Function.update_of_ne h]
      exact continuous_const
  have hc : Continuous (fun t : ℝ => -(t * boundaryValue g n (Function.update L i t))) := by
    unfold boundaryValue
    fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => cap_length_at hr i L t) (hc.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_neg, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_div, cap_zero] at eq
  linarith only [eq]

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
