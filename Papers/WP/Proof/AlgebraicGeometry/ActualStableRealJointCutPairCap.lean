import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutBoundaryClass

/-! Integration of a capped class over the actual pair-collision divisor. -/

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

variable {B : Type} [CommRing B] [Algebra ℝ B]

def pairAmbient (i : Fin n) (L : Fin n → ℝ) (K : B) (p : Fin n → B) : B :=
  (2 * Real.pi ^ 2) • K + ∑ j ∈ Finset.univ.erase i, (L j ^ 2 / 2) • p j

private theorem pair_restrict {A : Type} [CommRing A] [Algebra ℝ A]
    (f : A →+* B) (i : Fin n) (L : Fin n → ℝ)
    (K : B) (p : Fin n → B) (k : A) (q : Fin n → A) (e : B)
    (hs : ∀ (t : ℝ) (x : A), f (t • x) = t • f x)
    (hk : e * K = e * f k) (hp : ∀ j, i ≠ j → e * p j = e * f (q j))
    (he : e * (-e) = e * f (q i)) :
    e * (pairAmbient i L K p + (L i ^ 2 / 2) • (-e)) =
      e * f ((2 * Real.pi ^ 2) • k + ∑ j, (L j ^ 2 / 2) • q j) := by
  rw [pairAmbient, map_add, hs, map_sum, ← Finset.sum_erase_add _
    (fun j => f ((L j ^ 2 / 2) • q j)) (Finset.mem_univ i), ← add_assoc]
  simp only [mul_add, mul_smul_comm, hk, he, hs, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j hj =>
    congrArg ((L j ^ 2 / 2) • ·) (hp j (Finset.mem_erase.mp hj).1.symm)

omit [Algebra ℝ B] in
private theorem pair_pow {e a b : B} (h : e * a = e * b) (k : ℕ) :
    e * a ^ k = e * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_comm (b ^ k), ← mul_assoc,
      h, mul_assoc, mul_comm b]

def uncappedClass (i : Fin n) (L : Fin n → ℝ) : (Y₀).evenCohomologyRing :=
  @pairAmbient n _ (Y₀).evenCohomologyCommRing (Y₀).evenCohomologyAlgebra i L
    (sourceLog hr).inEvenRing (fun j => (C₀ j.succ).inEvenRing)

def capClass (i : Fin n) (L : Fin n → ℝ) (s : ℝ) : (Y₀).evenCohomologyRing :=
  uncappedClass hr i L + s • (-collisionClass hr i)

theorem cap_restriction (i : Fin n) (L : Fin n → ℝ) :
    collisionClass hr i * capClass hr i L (L i ^ 2 / 2) =
      collisionClass hr i * (T₀).map.pull (boundaryClass hr L) :=
  @pair_restrict n _ (Y₀).evenCohomologyCommRing (Y₀).evenCohomologyAlgebra
    _ (ring hr) (algebra hr) (T₀).map.pull i L
    (sourceLog hr).inEvenRing (fun j => (C₀ j.succ).inEvenRing)
    (kappa₁ hr) (marked hr) (collisionClass hr i)
    (pull_scalar (T₀).map) (collision_kappa hr i) (collision_marked hr i) (collision_square hr i)

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
theorem cap_section (i : Fin n) (L : Fin n → ℝ) (d : ℕ) :
    IC (collisionClass hr i * capClass hr i L (L i ^ 2 / 2) ^ d) =
      actualIntegral hr (boundaryClass hr L ^ d) := by
  refine (congrArg (IC) (@pair_pow _ (Y₀).evenCohomologyCommRing _ _ _
    (cap_restriction hr i L) d)).trans ?_
  rw [← map_pow]
  exact collision_push hr i _

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
theorem cap_integral (i : Fin n) (L : Fin n → ℝ) :
    IC (collisionClass hr i * capClass hr i L (L i ^ 2 / 2) ^ WP.dimension g n) /
      (WP.dimension g n).factorial = boundaryValue g n L :=
  (congrArg (· / ((WP.dimension g n).factorial : ℝ))
    (cap_section hr i L (WP.dimension g n))).trans (boundary_integral hr L)

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
