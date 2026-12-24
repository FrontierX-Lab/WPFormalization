import Papers.WP.Proof.Intersection.LenardResolvent

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

/-- `(2n-1)!!`, with the empty product equal to one. -/
def lenardScale : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1)*lenardScale n

@[simp] theorem lenardScale_zero : lenardScale 0 = 1 := rfl
@[simp] theorem lenardScale_succ (n : ℕ) :
    lenardScale (n+1) = (2*n+1)*lenardScale n := rfl

theorem lenardScale_pos (n : ℕ) : 0 < lenardScale n := by
  induction n with
  | zero => norm_num
  | succ n ih => exact Nat.mul_pos (by omega) ih

def lenardDensity (n : ℕ) : Jet :=
  C ((lenardScale n : ℚ)⁻¹) * resolventCoefficient n

@[simp] theorem dx_C_mul (a : ℚ) (p : Jet) : dx (C a*p) = C a*dx p := by
  simp [Derivation.leibniz, MvPolynomial.derivation_C, smul_eq_mul]

@[simp] theorem iterate_dx_C_mul (a : ℚ) (p : Jet) (k : ℕ) :
    (dx : Jet → Jet)^[k] (C a*p) = C a*((dx : Jet → Jet)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, dx_C_mul]

/-- Gel'fand–Dikii's exact all-order normalization of the Lenard recursion. -/
theorem lenardDensity_recursion (n : ℕ) :
    (2*(n:Jet)+1) * dx (lenardDensity (n+1)) =
      X 1 * lenardDensity n + 2*X 0 * dx (lenardDensity n) +
      C (1/4) * (dx : Jet → Jet)^[3] (lenardDensity n) := by
  simp only [lenardDensity, dx_C_mul, iterate_dx_C_mul]
  apply MvPolynomial.funext
  intro x
  have h := congrArg (MvPolynomial.eval x) (resolventCoefficient_lenard n)
  have hw : (lenardScale n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lenardScale_pos n))
  have hn : (2*(n:ℚ)+1) ≠ 0 := by positivity
  simp only [map_add, map_mul, map_ofNat, map_one, eval_X, eval_C] at h ⊢
  simp only [lenardScale_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, map_natCast]
  field_simp [hw, hn]
  linear_combination h

@[simp] theorem lenardDensity_zero : lenardDensity 0 = 1 := by
  simp [lenardDensity]

@[simp] theorem resolventCoefficient_one : resolventCoefficient 1 = X 0 := by
  rw [resolventCoefficient.eq_2]
  simp [resolventCoefficient_zero]
  apply MvPolynomial.funext
  intro x
  simp

@[simp] theorem lenardDensity_one : lenardDensity 1 = X 0 := by
  simp [lenardDensity, lenardScale]

/-- The all-order construction agrees with the project's exact first KdV density. -/
theorem lenardDensity_two : lenardDensity 2 = densityTwo := by
  simp only [lenardDensity, lenardScale]
  rw [resolventCoefficient.eq_2]
  simp [Fin.sum_univ_succ, resolventCoefficient_one, resolventCoefficient_zero,
    Function.iterate_succ_apply', dx_X]
  apply MvPolynomial.funext
  intro x
  simp [densityTwo]
  ring

end WP.Analysis.DifferentialPolynomials
