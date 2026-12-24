import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMassGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedPullActual

/-! Reading the first two coefficients of the integral of an affine power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Polynomial Leading

namespace ClosedFibre


variable {B : Type} [CommRing B] [Algebra ℝ B] (a b : B)

def pencil : ℕ → (B →ₗ[ℝ] ℝ) → ℝ[X]
  | 0, I => C (I 1)
  | n + 1, I => pencil n (I.comp (LinearMap.mul ℝ B a)) +
      Polynomial.X * pencil n (I.comp (LinearMap.mul ℝ B b))

theorem pencil_degree (n : ℕ) (I : B →ₗ[ℝ] ℝ) :
    (pencil a b n I).natDegree ≤ n := by
  induction n generalizing I with
  | zero => simp [pencil]
  | succ n ih =>
    rw [pencil]
    refine natDegree_add_le_of_degree_le ((ih _).trans (Nat.le_succ _))
      (natDegree_mul_le.trans ?_)
    rw [natDegree_X,add_comm]
    exact Nat.add_le_add_right (ih _) _

theorem pencil_eval (n : ℕ) (I : B →ₗ[ℝ] ℝ) (t : ℝ) :
    (pencil a b n I).eval t = I ((a + t • b) ^ n) := by
  induction n generalizing I with
  | zero => simp [pencil]
  | succ n ih =>
    rw [pencil,eval_add,eval_mul,eval_X,ih,ih,pow_succ',add_mul,smul_mul_assoc,map_add,
      map_smul,smul_eq_mul]
    rfl

theorem pencil_zero (n : ℕ) (I : B →ₗ[ℝ] ℝ) :
    (pencil a b n I).coeff 0 = I (a ^ n) := by
  simpa only [zero_smul,add_zero,coeff_zero_eq_eval_zero] using pencil_eval a b n I 0

theorem pencil_first (n : ℕ) (I : B →ₗ[ℝ] ℝ) :
    (pencil a b (n + 1) I).coeff 1 = (n + 1 : ℝ) * I (a ^ n * b) := by
  induction n generalizing I with
  | zero => simp [pencil]
  | succ n ih =>
    rw [pencil,coeff_add,coeff_X_mul _ 0,pencil_zero,ih]
    change (n + 1 : ℝ) * I (a * (a ^ n * b)) + I (b * a ^ (n + 1)) = _
    rw [mul_comm b,← mul_assoc,← pow_succ',Nat.cast_succ]
    ring

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
