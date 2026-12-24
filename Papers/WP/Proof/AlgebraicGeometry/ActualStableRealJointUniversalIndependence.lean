import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalFunctions
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalLifts

/-! The lowest nonzero term rules out a nonzero constant in the Euler equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

local notation "X₀" => PowerSeries.X

private theorem euler_shift (a : PowerSeries ℝ) (k : ℕ) :
    X₀ * derivative (X₀ ^ k * a) =
      X₀ ^ k * ((k : PowerSeries ℝ) * a + X₀ * derivative a) := by
  rw [Bessel.product_derivative, derivative_pow, derivative_X]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ]
    ring

private theorem resonance_shift {a u : PowerSeries ℝ} {n : ℕ}
    (ha : constantCoeff a ≠ 0) (hu : constantCoeff u = 0)
    (k : ℕ) (B : PowerSeries ℝ)
    (he : X₀ * (a * derivative B - B * derivative a) =
      ((k : PowerSeries ℝ) - 2 * u) * a * B +
        2 * ((n : PowerSeries ℝ) - 1) * X₀ ^ k * a ^ 2) :
    n = 1 := by
  induction k generalizing B with
  | zero =>
    have hc := congrArg constantCoeff he
    simp [hu, ha] at hc
    have ht : constantCoeff (2 : PowerSeries ℝ) ≠ 0 := by
      rw [← one_add_one_eq_two, map_add, map_one]
      norm_num
    exact_mod_cast sub_eq_zero.mp (hc.resolve_left ht)
  | succ k ih =>
    rw [pow_succ] at he
    have hc := congrArg constantCoeff he
    have hb : constantCoeff B = 0 := by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      simpa [hu, ha, hk] using hc.symm
    obtain ⟨b, rfl⟩ := X_dvd_iff.mpr hb
    apply ih b
    apply X_pow_mul_cancel (k := 1)
    rw [pow_one]
    rw [Bessel.product_derivative, derivative_X, Nat.cast_succ] at he
    linear_combination he

theorem resonance {A B u : PowerSeries ℝ} {n : ℕ} (ha : A ≠ 0) (hu : constantCoeff u = 0)
    (he : X₀ * (A * derivative B - B * derivative A) =
      -2 * u * A * B + 2 * ((n : PowerSeries ℝ) - 1) * A ^ 2) :
    n = 1 := by
  let a := divXPowOrder A
  let k := A.order.toNat
  have hA : X₀ ^ k * a = A := X_pow_order_mul_divXPowOrder
  have h0 : constantCoeff a ≠ 0 := mt constantCoeff_divXPowOrder_eq_zero_iff.mp ha
  apply resonance_shift h0 hu k B
  apply X_pow_mul_cancel (k := k)
  rw [← hA, mul_sub, mul_left_comm X₀ B, euler_shift] at he
  linear_combination he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! A rational function cannot solve the characteristic Riccati equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Polynomial

private theorem euler_degree (a : Polynomial ℝ) :
    (Polynomial.X * Polynomial.derivative a).natDegree ≤ a.natDegree := by
  by_cases he : a.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero he, derivative_C, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  have h := natDegree_mul_le (p := Polynomial.X) (q := Polynomial.derivative a)
  rw [natDegree_X] at h
  have := natDegree_derivative_le a
  omega

private theorem degrees_impossible (a b : Polynomial ℝ) (ha : a ≠ 0)
    (he : Polynomial.X * Polynomial.derivative a * b -
      Polynomial.X * Polynomial.derivative b * a = b ^ 2 + Polynomial.X * a ^ 2) :
    False := by
  have hl : (b ^ 2 + Polynomial.X * a ^ 2).natDegree ≤ a.natDegree + b.natDegree := by
    rw [← he]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add_right (euler_degree a) _)
    · rw [Nat.add_comm]
      exact natDegree_mul_le.trans (Nat.add_le_add_right (euler_degree b) _)
  have h1 := natDegree_pow b 2
  have h2 : (Polynomial.X * a ^ 2).natDegree = 2 * a.natDegree + 1 := by
    rw [natDegree_X_mul (pow_ne_zero _ ha), natDegree_pow]
  rcases lt_or_ge a.natDegree b.natDegree with h|h
  · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)] at hl
    omega
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega)] at hl
  omega

private theorem clear_linear {A B : PowerSeries ℝ}
    (hu : PowerSeries.X * PowerSeries.derivative u = u ^ 2 + PowerSeries.X)
    (hp : A * u + B = 0) :
    PowerSeries.X * PowerSeries.derivative A * B - PowerSeries.X * PowerSeries.derivative B * A =
      B ^ 2 + PowerSeries.X * A ^ 2 := by
  have hd := congrArg (fun f => PowerSeries.derivative f) hp
  change PowerSeries.derivative (A * u + B) = PowerSeries.derivative (0 : PowerSeries ℝ) at hd
  rw [map_add, map_zero, Bessel.product_derivative] at hd
  linear_combination
    (PowerSeries.X * PowerSeries.derivative A + A * u - B) * hp -
      PowerSeries.X * A * hd + A ^ 2 * hu

theorem linear_impossible (hu : PowerSeries.X * PowerSeries.derivative u = u ^ 2 + PowerSeries.X)
    (p : Polynomial (Polynomial ℝ)) (hn : p.natDegree = 1) (hp : evalXY p = 0) : False := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hn
  rw [map_add, map_mul, evalXY_C, evalXY_C, evalXY_X] at hp
  apply degrees_impossible a b ha
  apply Polynomial.coe_injective ℝ
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow,
    Polynomial.coe_X, ← PowerSeries.derivative_coe]
  exact clear_linear hu hp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The first two derivatives of a minimal relation force degree one. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

private theorem dy_reduce (n : ℕ) (p : Polynomial (Polynomial ℝ)) :
    Polynomial.derivative (reduceTop n p) =
      reduceTop n (Polynomial.derivative p) +
        2 * Polynomial.X * Polynomial.derivative p - (n : Polynomial (Polynomial ℝ)) * p := by
  rw [reduceTop,reduceTop,map_sub,dy_flow,Polynomial.derivative_mul,Polynomial.derivative_mul,
    Polynomial.derivative_X,Polynomial.derivative_natCast]
  ring

private theorem ddy_reduce (n : ℕ) (p : Polynomial (Polynomial ℝ)) :
    Polynomial.derivative (Polynomial.derivative (reduceTop n p)) =
      reduceTop n (Polynomial.derivative (Polynomial.derivative p)) +
        4 * Polynomial.X * Polynomial.derivative (Polynomial.derivative p) +
        (2 - 2 * (n : Polynomial (Polynomial ℝ))) * Polynomial.derivative p := by
  rw [dy_reduce,map_sub,map_add Polynomial.derivative,dy_reduce]
  simp only [Polynomial.derivative_mul,Polynomial.derivative_X,Polynomial.derivative_natCast,
    Polynomial.derivative_ofNat]
  ring

theorem degree_one (n : ℕ) (p : Polynomial (Polynomial ℝ)) (a b : Polynomial ℝ)
    (hp : evalXY p = 0) (ha : evalXY (Polynomial.derivative p) ≠ 0)
    (hl : (a : PowerSeries ℝ) ≠ 0)
    (h : Polynomial.C a * reduceTop n p = Polynomial.C b * p) :
    n = 1 := by
  have e := congrArg Polynomial.derivative h
  rw [Polynomial.derivative_C_mul,Polynomial.derivative_C_mul] at e
  have f := congrArg Polynomial.derivative e
  rw [Polynomial.derivative_C_mul,Polynomial.derivative_C_mul,ddy_reduce] at f
  rw [dy_reduce] at e
  have e₁ := congrArg evalXY e
  have e₂ := congrArg evalXY f
  simp only [reduceTop,map_mul,map_add,map_sub,eval_flow,evalXY_C,evalXY_X,hp,
    map_ofNat,map_natCast] at e₁ e₂
  refine resonance (B := evalXY (Polynomial.derivative (Polynomial.derivative p)))
    ha u_zero ?_
  apply mul_left_cancel₀ hl
  linear_combination evalXY (Polynomial.derivative p) * e₂ -
    evalXY (Polynomial.derivative (Polynomial.derivative p)) * e₁

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! Algebraic independence of the two variables used to read the characteristic. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

theorem eval_injective : Function.Injective evalXY := by
  by_contra h
  obtain ⟨n,p,a,b,hn,hp,ha,hl,he⟩ := minimal_relation h
  exact linear_impossible u_deriv p (hn.trans (degree_one n p a b hp ha hl he)) hp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end

/-! The top coefficient rules out nonzero polynomial solutions of the Euler equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Polynomial

private theorem flow_above (p : Polynomial (Polynomial ℝ)) :
    (flow p).coeff (p.natDegree + 1) = (p.natDegree : Polynomial ℝ) * p.leadingCoeff := by
  have h1 : p.coeff (p.natDegree + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : p.coeff (p.natDegree + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [flow, sq, add_mul, mul_assoc Polynomial.X, coeff_add, coeff_add,
    coeff_theta, coeff_X_mul, coeff_C_mul, coeff_derivative, h1, h2, map_zero,
    mul_zero, zero_mul, mul_zero, add_zero, zero_add]
  change _ = (p.natDegree : Polynomial ℝ) * p.coeff p.natDegree
  cases p.natDegree with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

theorem euler_vanish (p : Polynomial (Polynomial ℝ)) (m a : ℕ) (ha : 0 < a)
    (he : PowerSeries.X * PowerSeries.derivative (evalXY p) =
      ((m : PowerSeries ℝ) - (a : PowerSeries ℝ) * u) * evalXY p) : p = 0 := by
  have hf : flow p =
      ((m : Polynomial (Polynomial ℝ)) - (a : Polynomial (Polynomial ℝ)) * Polynomial.X) * p := by
    apply eval_injective
    rw [eval_flow, he, map_mul, map_sub, map_mul, map_natCast, map_natCast, evalXY_X]
  have hc := flow_above p
  rw [hf, sub_mul, mul_assoc, coeff_sub, coeff_natCast_mul, coeff_natCast_mul, coeff_X_mul,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < p.natDegree + 1 by omega), mul_zero] at hc
  have hn : ((p.natDegree + a : ℕ) : Polynomial ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  by_contra hp
  apply mul_ne_zero hn (leadingCoeff_ne_zero.mpr hp)
  rw [Nat.cast_add, add_mul, ← hc]
  change 0 - ↑a * p.leadingCoeff + ↑a * p.leadingCoeff = 0
  exact sub_add_cancel _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
