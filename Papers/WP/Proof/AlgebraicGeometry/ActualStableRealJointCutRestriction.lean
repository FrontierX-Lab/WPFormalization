import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDiskRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropLogarithmic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMassLimits

/-! Restrict the logarithmic and marked classes to an actual pair-collision divisor. -/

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

private theorem restrict_neg {B : Type} [CommRing B] {x y e : B}
    (h : x = y + e) (hz : e * x = 0) : e * (-e) = e * y := by
  rw [h, mul_add] at hz
  rw [mul_neg]
  exact (eq_neg_of_add_eq_zero_left hz).symm

private theorem restrict_pull {B : Type} [CommRing B] {x y e t : B}
    (h : x = y + t) (hz : t * e = 0) : e * x = e * y := by
  rw [h, mul_add, mul_comm e t, hz, add_zero]

def collisionClass (i : Fin n) : (Y₀).evenCohomologyRing :=
  (E₀ i).inEvenRing

theorem collision_square (i : Fin n) :
    collisionClass hr i * (-collisionClass hr i) =
      collisionClass hr i * (T₀).map.pull (marked hr i) :=
  @restrict_neg _ (Y₀).evenCohomologyCommRing _ _ _ (retained (connections hr) C₀ T₀ i)
    ((actualCollision hr).self U₀ V₀ (connections hr) C₀ i)

theorem collision_kappa (i : Fin n) :
    collisionClass hr i * (sourceLog hr).inEvenRing =
      collisionClass hr i * (T₀).map.pull (kappa₁ hr) :=
  @restrict_pull _ (Y₀).evenCohomologyCommRing _ _ _ _ (logarithmic_pull hr)
    ((actualCollision hr).fresh U₀ V₀ (connections hr) C₀ i)

theorem collision_marked (i j : Fin n) (hij : i ≠ j) :
    collisionClass hr i * (C₀ j.succ).inEvenRing =
      collisionClass hr i * (T₀).map.pull (marked hr j) :=
  @restrict_pull _ (Y₀).evenCohomologyCommRing _ _ _ _ (retained (connections hr) C₀ T₀ j)
    ((actualCollision hr).cross U₀ V₀ (connections hr) C₀ j i hij.symm)

theorem collision_push (i : Fin n) (x : Carrier hr) :
    IC (collisionClass hr i * (T₀).map.pull x) = actualIntegral hr x := by
  refine (integral_section T₀ U₀ V₀ _ _ hr (exceptional_degree hr) i x).trans ?_
  change _ = (realDiagram (comparisons hr)).integrateEven _ (actualPair hr) x
  rw [actual_pair_independent hr U₀]

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
