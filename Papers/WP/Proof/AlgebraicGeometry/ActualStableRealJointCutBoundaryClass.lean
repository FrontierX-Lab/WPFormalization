import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutRestriction

/-! Scalar linearity of the actual pullback and the shifted class on the lower atlas. -/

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

set_option synthInstance.maxHeartbeats 180000 in
-- The same quotient modules occur in the algebra and the graded direct sum.
set_option maxHeartbeats 1750000 in
-- Compare the real scalar action one degree at a time.
theorem pull_scalar {I J A B : Type} {d e : ℕ}
    {C : OpenSmoothChartArrows I A (RealModel e)}
    {D : OpenSmoothChartArrows J B (RealModel d)}
    (F : LocalMap C D) (r : ℝ) (x : D.evenCohomologyRing) :
    F.pull (r • x) = r • F.pull x := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | of i x =>
    change F.pull (r • DirectSum.lof ℝ ℕ D.evenClass i x) = _
    rw [← map_smul]
    change F.pull (DirectSum.of D.evenClass i (r • x)) = _
    rw [F.pull_of, F.pull_of, map_smul]
    exact map_smul (DirectSum.lof ℝ ℕ C.evenClass i) _ _

def boundaryClass (L : Fin n → ℝ) : Carrier hr :=
  (2 * Real.pi ^ 2) • kappa₁ hr + ∑ j, (L j ^ 2 / 2) • marked hr j

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
theorem boundary_integral (L : Fin n → ℝ) :
    actualIntegral hr (boundaryClass hr L ^ WP.dimension g n) / (WP.dimension g n).factorial =
      boundaryValue g n L := by
  unfold boundaryValue
  rw [cohomologyData_stable hr,
    ← WP.External.physical_shifted_class_integral_eq_boundary_polynomial _ hr L,
    WP.External.DMClasses.wolpert]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
