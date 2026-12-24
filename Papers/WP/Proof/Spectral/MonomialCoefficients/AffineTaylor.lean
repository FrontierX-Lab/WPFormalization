import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.MonomialCoefficients
open Set Polynomial

lemma iterate_eval_eq_factorial_taylor_coeff (p : ℝ[X]) (k : ℕ) :
    (Polynomial.derivative^[k] p).eval 1 = (k.factorial:ℝ)*(Polynomial.taylor 1 p).coeff k := by
  have he : Polynomial.derivative^[k] p = k.factorial • Polynomial.hasseDeriv k p := by
    simpa only [LinearMap.smul_apply] using
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := k)) p).symm
  rw [he,Polynomial.eval_smul,Polynomial.taylor_coeff]
  simp only [nsmul_eq_mul]

/-- Both signs of the already proved extremal derivative theorem control
every Taylor coefficient; no Chebyshev expansion infrastructure is needed. -/
lemma taylor_coeff_abs_le_Chebyshev {p : ℝ[X]} {n : ℕ}
    (hdeg : p.natDegree ≤ n) (hbound : ∀ x ∈ Icc (-1:ℝ) 1, |p.eval x| ≤ 1) (k : ℕ) :
    |(Polynomial.taylor 1 p).coeff k| ≤ (Polynomial.taylor 1 (Polynomial.Chebyshev.T ℝ n)).coeff k := by
  have hp := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := n) (P := p) (k := k) (x := 1) le_rfl (degree_le_of_natDegree_le hdeg) hbound
  have hn := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := n) (P := -p) (k := k) (x := 1) le_rfl
    (by simpa only [degree_neg] using degree_le_of_natDegree_le hdeg)
    (by intro x hx;simpa only [eval_neg,abs_neg] using hbound x hx)
  simp only [Polynomial.iterate_derivative_neg,eval_neg] at hn
  have habs : |(Polynomial.derivative^[k] p).eval 1| ≤
      (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ n)).eval 1 :=
    abs_le.mpr ⟨by linarith,hp⟩
  rw [iterate_eval_eq_factorial_taylor_coeff,iterate_eval_eq_factorial_taylor_coeff,abs_mul,
    abs_of_pos (show (0:ℝ) < k.factorial by exact_mod_cast Nat.factorial_pos k)] at habs
  exact _root_.le_of_mul_le_mul_left habs (show (0:ℝ) < k.factorial by exact_mod_cast Nat.factorial_pos k)

lemma affine_reflect_degree (q : ℝ[X]) (n : ℕ) (hq : q.natDegree ≤ n) :
    (q.comp (C (-1/2:ℝ)*X+C (1/2:ℝ))).natDegree ≤ n := by
  have ha : (C (-1/2:ℝ)*X+C (1/2:ℝ)).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_C_mul_X _ (by norm_num)]
    · simp
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ ha).trans (by simpa using hq))

/-- Exact reflected affine Taylor reconstruction on the original q. -/
lemma affine_taylor_reconstruction (q : ℝ[X]) :
    (Polynomial.taylor 1 (q.comp (C (-1/2:ℝ)*X+C (1/2:ℝ)))).comp (C (-2:ℝ)*X) = q := by
  apply Polynomial.funext
  intro x
  simp only [eval_comp,Polynomial.taylor_eval,eval_add,eval_mul,eval_C,eval_X]
  congr 1
  ring

lemma coeff_abs_eq_reflected_taylor (q : ℝ[X]) (k : ℕ) :
    |q.coeff k| = (2:ℝ)^k*
      |(Polynomial.taylor 1 (q.comp (C (-1/2:ℝ)*X+C (1/2:ℝ)))).coeff k| := by
  have he := congrArg (fun p : ℝ[X] => p.coeff k) (affine_taylor_reconstruction q)
  rw [comp_C_mul_X_coeff] at he
  rw [←he,abs_mul,abs_pow]
  norm_num
  ring

/-- Bounded real polynomial on the unit interval: the full coefficient l1
sum is at most T_n(3), including n=0 and the zero polynomial. -/
lemma unit_interval_coefficient_sum (q : ℝ[X]) (n : ℕ) (hq : q.natDegree ≤ n)
    (hbound : ∀ x ∈ Icc (0:ℝ) 1, |q.eval x| ≤ 1) :
    (∑ k ∈ Finset.range (n+1), |q.coeff k|) ≤ (Polynomial.Chebyshev.T ℝ n).eval 3 := by
  let r : ℝ[X] := q.comp (C (-1/2:ℝ)*X+C (1/2:ℝ))
  have hr : r.natDegree ≤ n := affine_reflect_degree q n hq
  have hb : ∀ x ∈ Icc (-1:ℝ) 1, |r.eval x| ≤ 1 := by
    intro x hx
    have hh : (-1/2:ℝ)*x+1/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hx.1,hx.2]
    simpa only [r,eval_comp,eval_add,eval_mul,eval_C,eval_X] using hbound _ hh
  calc
    (∑ k ∈ Finset.range (n+1), |q.coeff k|) =
        ∑ k ∈ Finset.range (n+1), (2:ℝ)^k*|(Polynomial.taylor 1 r).coeff k| := by
      apply Finset.sum_congr rfl
      intro k hk
      exact coeff_abs_eq_reflected_taylor q k
    _ ≤ ∑ k ∈ Finset.range (n+1), (2:ℝ)^k*(Polynomial.taylor 1 (Polynomial.Chebyshev.T ℝ n)).coeff k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (taylor_coeff_abs_le_Chebyshev hr hb k) (by positivity)
    _ = (Polynomial.Chebyshev.T ℝ n).eval 3 := by
      have he := Polynomial.eval_eq_sum_range'
        (p := Polynomial.taylor 1 (Polynomial.Chebyshev.T ℝ n))
        (n := n+1) (by simp only [Polynomial.natDegree_taylor,Polynomial.Chebyshev.natDegree_T];omega) (2:ℝ)
      simp only [Polynomial.taylor_eval] at he
      norm_num only [show (2:ℝ)+1=3 by norm_num] at he
      rw [he]
      apply Finset.sum_congr rfl
      intro k hk
      ring

#print axioms iterate_eval_eq_factorial_taylor_coeff
#print axioms taylor_coeff_abs_le_Chebyshev
#print axioms affine_reflect_degree
#print axioms affine_taylor_reconstruction
#print axioms coeff_abs_eq_reflected_taylor
#print axioms unit_interval_coefficient_sum
end WP.V5.Spectral.MonomialCoefficients
