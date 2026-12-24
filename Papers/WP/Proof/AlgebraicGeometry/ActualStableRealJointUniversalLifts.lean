import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalFunctions

/-! Polynomial evaluation at the scaled first insertion. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

def u : PowerSeries ℝ := PowerSeries.X * Bessel.b 0

def evalXY : Polynomial (Polynomial ℝ) →+* PowerSeries ℝ :=
  Polynomial.eval₂RingHom Polynomial.coeToPowerSeries.ringHom u

theorem evalXY_X : evalXY Polynomial.X = u :=
  Polynomial.eval₂_X _ _

theorem evalXY_C (p : Polynomial ℝ) : evalXY (Polynomial.C p) = (p : PowerSeries ℝ) :=
  Polynomial.eval₂_C _ _

theorem evalXY_C_X : evalXY (Polynomial.C Polynomial.X) = PowerSeries.X := by
  rw [evalXY_C,Polynomial.coe_X]

theorem evalXY_C_C (r : ℝ) : evalXY (Polynomial.C (Polynomial.C r)) = PowerSeries.C r := by
  rw [evalXY_C,Polynomial.coe_C]

theorem u_zero : constantCoeff u = 0 := by simp [u]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The Riccati equation and its polynomial lift. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

theorem u_deriv : PowerSeries.X * derivative u = u ^ 2 + PowerSeries.X := by
  rw [u,Bessel.product_derivative,derivative_X,Bessel.b_deriv]
  linear_combination PowerSeries.X * b_one

def theta (p : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  p.sum fun n a => Polynomial.monomial n (Polynomial.X * Polynomial.derivative a)

theorem coeff_theta (p : Polynomial (Polynomial ℝ)) (k : ℕ) :
    (theta p).coeff k = Polynomial.X * Polynomial.derivative (p.coeff k) := by
  rw [theta,Polynomial.coeff_sum,Polynomial.sum_def,Finset.sum_eq_single k]
  · rw [Polynomial.coeff_monomial,ite_eq_left rfl]
  · intro j _ hj
    rw [Polynomial.coeff_monomial,ite_eq_right hj]
  · intro hk
    rw [Polynomial.coeff_monomial,ite_eq_left rfl,Polynomial.notMem_support_iff.mp hk,
      map_zero,mul_zero]

theorem dy_theta (p : Polynomial (Polynomial ℝ)) :
    Polynomial.derivative (theta p) = theta (Polynomial.derivative p) := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_derivative,coeff_theta,coeff_theta,Polynomial.coeff_derivative,
    Polynomial.derivative_mul,map_add Polynomial.derivative,Polynomial.derivative_natCast,
    Polynomial.derivative_one]
  ring

def flow (p : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  theta p + (Polynomial.X ^ 2 + Polynomial.C Polynomial.X) * Polynomial.derivative p

theorem dy_flow (p : Polynomial (Polynomial ℝ)) :
    Polynomial.derivative (flow p) =
      flow (Polynomial.derivative p) + 2 * Polynomial.X * Polynomial.derivative p := by
  rw [flow,flow,map_add,dy_theta,Polynomial.derivative_mul,map_add,
    Polynomial.derivative_C,Polynomial.derivative_X_pow,map_natCast]
  norm_num
  ring

private theorem theta_add (p q : Polynomial (Polynomial ℝ)) :
    theta (p + q) = theta p + theta q := by
  apply Polynomial.ext
  intro k
  simp only [coeff_theta,Polynomial.coeff_add,map_add Polynomial.derivative,mul_add]

private theorem theta_mono (a : Polynomial ℝ) (k : ℕ) :
    theta (Polynomial.C a * Polynomial.X ^ k) =
      Polynomial.C (Polynomial.X * Polynomial.derivative a) * Polynomial.X ^ k := by
  apply Polynomial.ext
  intro j
  rw [coeff_theta,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_monomial,Polynomial.coeff_monomial]
  split <;> simp

theorem eval_flow (p : Polynomial (Polynomial ℝ)) :
    evalXY (flow p) = PowerSeries.X * derivative (evalXY p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : flow (p + q) = flow p + flow q := by
      rw [flow,theta_add,map_add Polynomial.derivative,mul_add,flow,flow]
      ring
    rw [hadd,map_add,hp,hq,map_add,map_add derivative,mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,flow,theta_mono,Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow]
    have hc : ((n : Polynomial ℝ) : PowerSeries ℝ) = n :=
      map_natCast Polynomial.coeToPowerSeries.ringHom n
    simp only [map_add,map_mul,map_pow,evalXY_C,evalXY_X,Polynomial.coe_X,hc,
      Bessel.product_derivative,derivative_coe]
    rw [Derivation.leibniz_pow]
    simp only [smul_eq_mul]
    linear_combination -(a : PowerSeries ℝ) * n * u ^ (n-1) * u_deriv

def reduceTop (n : ℕ) (p : Polynomial (Polynomial ℝ)) :=
  flow p - (n : Polynomial (Polynomial ℝ)) * Polynomial.X * p

theorem eval_reduceTop (n : ℕ) (p : Polynomial (Polynomial ℝ)) (hp : evalXY p = 0) :
    evalXY (reduceTop n p) = 0 := by
  rw [reduceTop,map_sub,eval_flow,map_mul,hp,map_zero,mul_zero,mul_zero,sub_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! A minimal polynomial in the kernel divides its reduced flow after clearing denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Polynomial

private theorem euler_coeff (p : Polynomial (Polynomial ℝ)) (i : ℕ) :
    (Polynomial.X * Polynomial.derivative p).coeff i = (i : Polynomial ℝ) * p.coeff i := by
  cases i with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem upper_zero (p : Polynomial (Polynomial ℝ)) {k : ℕ} (hk : p.natDegree < k) :
    (reduceTop p.natDegree p).coeff k = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 := coeff_eq_zero_of_natDegree_lt hk
  have h2 : p.coeff (i + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [reduceTop, flow, sq, add_mul, mul_assoc Polynomial.X,
    mul_assoc (p.natDegree : Polynomial (Polynomial ℝ)), coeff_sub, coeff_add, coeff_add,
    coeff_theta, coeff_X_mul, euler_coeff, coeff_C_mul, coeff_derivative, coeff_natCast_mul,
    coeff_X_mul, h1, h2]
  rcases (show i = p.natDegree ∨ p.natDegree < i by omega) with he|he
  · rw [he]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt he]
    simp

private theorem minimal_pair (h : ¬ Function.Injective evalXY) :
    ∃ p : Polynomial (Polynomial ℝ), p ≠ 0 ∧ evalXY p = 0 ∧
      ∀ q : Polynomial (Polynomial ℝ), q ≠ 0 → evalXY q = 0 → p.natDegree ≤ q.natDegree := by
  classical
  have ht : ∃ i : ℕ, ∃ p : Polynomial (Polynomial ℝ),
      p.natDegree = i ∧ p ≠ 0 ∧ evalXY p = 0 := by
    by_contra he
    apply h
    intro x y e
    by_contra hne
    exact he ⟨_, x - y, rfl, sub_ne_zero.mpr hne, by rw [map_sub, e, sub_self]⟩
  obtain ⟨p, hp, hn, hz⟩ := Nat.find_spec ht
  refine ⟨p, hn, hz, ?_⟩
  intro q hq he
  rw [hp]
  exact Nat.find_min' ht ⟨q, rfl, hq, he⟩

theorem minimal_relation (h : ¬ Function.Injective evalXY) :
    ∃ (n : ℕ) (p : Polynomial (Polynomial ℝ)) (a b : Polynomial ℝ),
      p.natDegree = n ∧ evalXY p = 0 ∧ evalXY (Polynomial.derivative p) ≠ 0 ∧
      (a : PowerSeries ℝ) ≠ 0 ∧ Polynomial.C a * reduceTop n p = Polynomial.C b * p := by
  obtain ⟨p, hp, hz, hmin⟩ := minimal_pair h
  have hn : p.natDegree ≠ 0 := by
    intro he
    have hc := eq_C_of_natDegree_eq_zero he
    rw [hc, evalXY_C] at hz
    have hc0 : p.coeff 0 = 0 := Polynomial.coe_injective ℝ (hz.trans Polynomial.coe_zero.symm)
    exact hp (hc.trans (by rw [hc0, map_zero]))
  have hd : evalXY (Polynomial.derivative p) ≠ 0 := by
    intro he
    exact (not_le_of_gt (natDegree_derivative_lt hn))
      (hmin _ (derivative_ne_zero.mpr hn) he)
  let a := p.coeff p.natDegree
  let r := reduceTop p.natDegree p
  let b := r.coeff p.natDegree
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have ha' : (a : PowerSeries ℝ) ≠ 0 := fun h0 =>
    ha (Polynomial.coe_injective ℝ (h0.trans Polynomial.coe_zero.symm))
  refine ⟨p.natDegree, p, a, b, rfl, hz, hd, ha', ?_⟩
  let q := Polynomial.C a * r - Polynomial.C b * p
  apply sub_eq_zero.mp
  change q = 0
  by_contra hq
  have hqz : evalXY q = 0 := by
    unfold q r
    rw [map_sub, map_mul, map_mul, hz, eval_reduceTop _ _ hz, mul_zero, mul_zero, sub_zero]
  have hk := hmin q hq hqz
  apply leadingCoeff_ne_zero.mpr hq
  change q.coeff q.natDegree = 0
  have hc (k : ℕ) : q.coeff k = a * r.coeff k - b * p.coeff k := by
    unfold q
    rw [coeff_sub, coeff_C_mul, coeff_C_mul]
  rw [hc]
  rcases hk.eq_or_lt with he|he
  · rw [← he]
    exact sub_eq_zero.mpr (mul_comm a b)
  · have hr : r.coeff q.natDegree = 0 := upper_zero p he
    rw [hr, coeff_eq_zero_of_natDegree_lt he, mul_zero, mul_zero, sub_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
