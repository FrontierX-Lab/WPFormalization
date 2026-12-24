import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferMarked

/-! Differentiate the compact cap after pulling an arbitrary class from the other pairs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

open Drop Physical OpenSmoothChartArrows MeasureTheory WP.External
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "R₁" => comparisons hr₁
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "Z₁" => realDiagram R₁
local notation "V₀" => cover hr
local notation "T₀" => markedProjection hr
local notation "d₀" => WP.dimension g (n + 1)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open WP.External.TopPairing
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "A₁" => Cutoffs.connection (FiniteCover.cutoffs (fullCover hr)) (R₁)

variable {B : Type} [CommRing B] [Algebra ℝ B]

private theorem evaluated_step (a b : B) (d : ℕ) (I : B →ₗ[ℝ] ℝ) (s : ℝ) :
    I ((a + s • b) ^ (d + 1)) =
      (I.comp (LinearMap.mul ℝ B a)) ((a + s • b) ^ d) +
      s * (I.comp (LinearMap.mul ℝ B b)) ((a + s • b) ^ d) := by
  rw [pow_succ', add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  rfl

private theorem evaluated_deriv (a b : B) (d : ℕ) (I : B →ₗ[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => I ((a + s • b) ^ (d + 1)))
      (((d : ℝ) + 1) * I (b * (a + t • b) ^ d)) t := by
  induction d generalizing I with
  | zero =>
    simp only [pow_one, map_add, map_smul, smul_eq_mul, Nat.cast_zero,
      zero_add, one_mul, pow_zero, mul_one]
    simpa using (hasDerivAt_id' t).mul_const (I b) |>.const_add (I a)
  | succ d ih =>
    have h := (ih (I.comp (LinearMap.mul ℝ B a))).add
      ((hasDerivAt_id' t).mul (ih (I.comp (LinearMap.mul ℝ B b))))
    have hm (x y : B) : LinearMap.mul ℝ B x y = x * y := rfl
    simp only [LinearMap.comp_apply, hm, one_mul] at h
    have he : I (b * (a + t • b) ^ (d+1)) =
        I (a * (b * (a + t • b) ^ d)) + t * I (b * (b * (a + t • b) ^ d)) := by
      rw [pow_succ', mul_left_comm, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
    simp_rw [evaluated_step a b (d + 1) I]
    convert h using 1
    · rfl
    rw [he, Nat.cast_succ]
    ring

theorem normalized_deriv (a e : B) (d : ℕ) (I : B →ₗ[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => I ((a + s • (-e)) ^ (d + 1)) / (d+1).factorial)
      (-(I (e * (a + t • (-e)) ^ d) / d.factorial)) t := by
  have h := (evaluated_deriv a (-e) d I t).div_const ((d+1).factorial : ℝ)
  convert h using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, neg_mul, map_neg]
  field_simp


omit [Algebra ℝ B] in
theorem restrict_pow {e a b : B} (h : e * a = e * b) (k : ℕ) :
    e * a ^ k = e * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_comm (b ^ k), ← mul_assoc,
      h, mul_assoc, mul_comm b]

def cutClass (i : Fin n) (W : Carrier hr) (s : ℝ) : (Y₀).evenCohomologyRing :=
  ((2 * Real.pi ^ 2) • (sourceLog hr).inEvenRing + (T₀).map.pull W) +
    s • (-collisionClass hr i)

def atBase (i : Fin n) (W : Carrier hr) (s : ℝ) : Carrier hr :=
  ((2 * Real.pi ^ 2) • kappa₁ hr + W) + s • Joint.marked hr i

private theorem restriction_algebra {A : Type} [CommRing A] [Algebra ℝ A]
    (f : A →+* B) (hf : ∀ (s : ℝ) (x : A), f (s • x) = s • f x)
    (e K : B) (k p a : A) (r s : ℝ) (h : e * K = e * f k) (h' : e * (-e) = e * f p) :
    e * ((r • K + f a) + s • (-e)) = e * f ((r • k + a) + s • p) := by
  simp only [map_add,hf,mul_add,mul_smul_comm,h,h']

theorem restrict (i : Fin n) (W : Carrier hr) (s : ℝ) :
    collisionClass hr i * cutClass hr i W s =
      collisionClass hr i * (T₀).map.pull (atBase hr i W s) :=
  @restriction_algebra _ (Y₀).evenCohomologyCommRing (Y₀).evenCohomologyAlgebra
    _ (ring hr) (algebra hr) (T₀).map.pull (pull_scalar (T₀).map) (collisionClass hr i)
    (sourceLog hr).inEvenRing (kappa₁ hr) (Joint.marked hr i) W (2 * Real.pi ^ 2) s
    (collision_kappa hr i) (collision_square hr i)

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real quotient structures associated with the fixed projection.
set_option maxHeartbeats 1500000 in
-- Compare the two cohomology rings along the chosen section.
theorem integrate_restriction (i : Fin n) (W : Carrier hr) (s : ℝ) (d : ℕ) :
    IC (collisionClass hr i * cutClass hr i W s ^ d) =
      actualIntegral hr (atBase hr i W s ^ d) := by
  refine (congrArg (IC) (@restrict_pow _ (Y₀).evenCohomologyCommRing _ _ _
    (restrict hr i W s) d)).trans ?_
  rw [← map_pow]
  exact collision_push hr i _

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
def profile (i : Fin n) (W : Carrier hr) (s : ℝ) :=
  IC (cutClass hr i W s ^ (WP.dimension g n + 1)) / (WP.dimension g n + 1).factorial

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem profile_deriv (i : Fin n) (W : Carrier hr) (s : ℝ) :
    HasDerivAt (profile hr i W)
      (-(actualIntegral hr (atBase hr i W s ^ WP.dimension g n) /
        (WP.dimension g n).factorial)) s := by
  rw [← integrate_restriction hr i W s]
  exact @normalized_deriv _ (Y₀).evenCohomologyCommRing (Y₀).evenCohomologyAlgebra
    ((2 * Real.pi ^ 2) • (sourceLog hr).inEvenRing + (T₀).map.pull W)
      (collisionClass hr i) (WP.dimension g n) IC s

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
