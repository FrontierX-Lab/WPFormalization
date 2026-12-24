import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MinusSecondBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual marked entire series and an absolute factorial majorant, uniform on
bounded real angle intervals. No coefficient/root asymptotic is used. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter

def markedTerm (n:ℕ) (y:ℂ) (θ:ℝ) : ℂ :=
  (-1:ℂ)^n*y^(n+1)*(θ:ℂ)^(2*n)/((n.factorial:ℂ)*((n+1).factorial:ℂ))

def markedMajorant (y:ℂ) (T:ℝ) (n:ℕ) : ℝ :=
  ‖y‖*(T^2*‖y‖)^n/(n.factorial:ℝ)

lemma marked_hasSum (y:ℂ) (θ:ℝ) :
    HasSum (fun n:ℕ=>markedTerm n y θ) (markedEntire θ y) := by
  convert (minusSecond_hasSum ((θ:ℂ)^2*y)).mul_left y using 1
  · ext n
    simp only [markedTerm,minusSecondTerm,mul_pow,←pow_mul,pow_succ]
    ring
  · unfold markedEntire
    ring

lemma markedTerm_norm (n:ℕ) (y:ℂ) (θ:ℝ) :
    ‖markedTerm n y θ‖=
      ‖y‖^(n+1)*|θ|^(2*n)/((n.factorial:ℝ)*((n+1).factorial:ℝ)) := by
  simp only [markedTerm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
    one_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]

lemma markedTerm_majorant (y:ℂ) (T θ:ℝ) (hθ:|θ| ≤ T) (n:ℕ) :
    ‖markedTerm n y θ‖ ≤ markedMajorant y T n := by
  have hT:0 ≤ T:=(abs_nonneg θ).trans hθ
  rw [markedTerm_norm]
  calc
    _ ≤ ‖y‖^(n+1)*T^(2*n)/((n.factorial:ℝ)*((n+1).factorial:ℝ)) := by gcongr
    _ ≤ ‖y‖^(n+1)*T^(2*n)/(n.factorial:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hf:(1:ℝ) ≤ (n+1).factorial:=by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos (n+1)))
      nlinarith [show (0:ℝ) ≤ n.factorial by positivity]
    _ = markedMajorant y T n := by
      unfold markedMajorant
      rw [mul_pow,←pow_mul,pow_succ]
      ring

lemma markedMajorant_nonneg (y:ℂ) (T:ℝ) (n:ℕ) : 0 ≤ markedMajorant y T n := by
  unfold markedMajorant
  positivity

lemma markedMajorant_summable (y:ℂ) (T:ℝ) : Summable (markedMajorant y T) := by
  change Summable (fun n:ℕ=>‖y‖*(T^2*‖y‖)^n/(n.factorial:ℝ))
  simpa only [mul_div_assoc] using
    (Real.summable_pow_div_factorial (T^2*‖y‖)).mul_left ‖y‖

lemma markedTerm_norm_summable (y:ℂ) (θ:ℝ) :
    Summable (fun n:ℕ=>‖markedTerm n y θ‖) := by
  exact Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (markedTerm_majorant y |θ| θ le_rfl)
    (markedMajorant_summable y |θ|)

lemma markedTerm_continuous (n:ℕ) (y:ℂ) : Continuous (markedTerm n y) := by
  unfold markedTerm
  fun_prop

lemma thirdDerivative_hasSum (z:ℂ) :
    HasSum (fun n:ℕ=>(-1:ℂ)^n*z^n/((n.factorial:ℂ)*((n+2).factorial:ℂ)))
      (iteratedDeriv 3 WP.X z) := by
  convert Complex.hasSum_taylorSeries_of_entire (iteratedDeriv_X_differentiable 3) 0 z using 1
  ext n
  rw [iteratedDeriv_X_add,show n+3=(n+2)+1 by omega,iteratedDeriv_X_succ_zero]
  simp only [sub_zero,smul_eq_mul,pow_add]
  norm_num
  ring

end WP.V5.Brownian.BC.CoefficientRoot
