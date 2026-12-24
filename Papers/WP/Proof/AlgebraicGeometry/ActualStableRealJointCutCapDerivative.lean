import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairCap

/-! Differentiate the actual normalized volume against the cap size or boundary length. -/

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

private theorem cap_deriv (a e : B) (d : ℕ) (I : B →ₗ[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => I ((a + s • (-e)) ^ (d + 1)) / (d+1).factorial)
      (-(I (e * (a + t • (-e)) ^ d) / d.factorial)) t := by
  have h := (evaluated_deriv a (-e) d I t).div_const ((d+1).factorial : ℝ)
  convert h using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, neg_mul, map_neg]
  field_simp

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
def capVolume (i : Fin n) (L : Fin n → ℝ) (s : ℝ) : ℝ :=
  IC (capClass hr i L s ^ (WP.dimension g n + 1)) / (WP.dimension g n + 1).factorial

theorem cap_volume_deriv (i : Fin n) (L : Fin n → ℝ) :
    HasDerivAt (capVolume hr i L) (-boundaryValue g n L) (L i ^ 2 / 2) := by
  rw [← cap_integral hr i L]
  exact @cap_deriv _ (Y₀).evenCohomologyCommRing (Y₀).evenCohomologyAlgebra
    (uncappedClass hr i L) (collisionClass hr i) (WP.dimension g n) IC (L i ^ 2 / 2)

theorem cap_length_deriv (i : Fin n) (L : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => capVolume hr i L (s ^ 2 / 2))
      (-(L i * boundaryValue g n L)) (L i) := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (L i) (L i) := by
    convert ((hasDerivAt_id' (L i)).pow 2).div_const 2 using 1
    norm_num
  have he := (cap_volume_deriv hr i L).comp (L i) h
  rw [neg_mul, mul_comm] at he
  exact he

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
