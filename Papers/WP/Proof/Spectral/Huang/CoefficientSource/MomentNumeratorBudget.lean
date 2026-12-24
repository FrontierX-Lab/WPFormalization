import Mathlib

namespace WP.V5.Spectral.CoefficientComposite
open Real

/-- Uniform absorption of the actual convolution support and amplitude in the
source moment constant. All parameters remain explicit; no orbital estimate
is a premise of this pure scalar lemma. -/
theorem moment_numerator_budget (C c K rho q s : ℕ) (L T B : ℝ)
    (hc : C*K+2 ≤ c) (hq : 1 ≤ q) (hs : 1 ≤ s) (hrho : rho ≤ K*q)
    (hB : 0 ≤ B) (hBc : B ≤ c) (hExp : exp (3*L) ≤ c) (hT : T ≤ (q:ℝ)*L) :
    ((C*rho:ℕ):ℝ)^(C*rho)*(s:ℝ)^q*exp (3*T)*B ≤ ((c*q*s:ℕ):ℝ)^(c*q) := by
  let v : ℝ := ((c*q:ℕ):ℝ)
  have hc1 : 1 ≤ c := by omega
  have hv1 : (1:ℝ) ≤ v := by dsimp [v];exact_mod_cast (show 1 ≤ c*q by nlinarith)
  have hcv : (c:ℝ) ≤ v := by dsimp [v];exact_mod_cast (le_mul_of_one_le_right (Nat.zero_le c) hq)
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hN : C*rho ≤ (C*K)*q := by nlinarith [Nat.mul_le_mul_left C hrho]
  have hExpB : exp (3*T) ≤ v^q := by
    calc
      _ ≤ exp ((q:ℝ)*(3*L)) := exp_le_exp.mpr (by linarith)
      _ = (exp (3*L))^q := exp_nat_mul _ _
      _ ≤ v^q := pow_le_pow_left₀ (exp_pos _).le (hExp.trans hcv) q
  have hBB : B ≤ v^q := (hBc.trans hcv).trans (le_self_pow₀ hv1 (by omega))
  have hbase : ((C*rho:ℕ):ℝ) ≤ v := by
    have hh : C*rho ≤ c*q := hN.trans (Nat.mul_le_mul_right q (show C*K ≤ c by omega))
    dsimp [v]
    exact_mod_cast hh
  have hcost : ((C*rho:ℕ):ℝ)^(C*rho) ≤ v^((C*K)*q) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _).trans (pow_le_pow_right₀ hv1 hN)
  have hV : v^((C*K)*q)*(s:ℝ)^q*exp (3*T)*B ≤ v^((C*K)*q)*(s:ℝ)^q*v^q*v^q :=
    mul_le_mul (mul_le_mul_of_nonneg_left hExpB (by positivity)) hBB hB (by positivity)
  calc
    _ ≤ v^((C*K)*q)*(s:ℝ)^q*exp (3*T)*B := by gcongr
    _ ≤ v^((C*K)*q)*(s:ℝ)^q*v^q*v^q := hV
    _ = v^((C*K+2)*q)*(s:ℝ)^q := by
      rw [show (C*K+2)*q=(C*K)*q+q+q by ring,pow_add,pow_add]
      ring
    _ ≤ v^(c*q)*(s:ℝ)^(c*q) := mul_le_mul
      (pow_le_pow_right₀ hv1 (Nat.mul_le_mul_right q hc))
      (pow_le_pow_right₀ hs1 (by nlinarith)) (by positivity) (by positivity)
    _ = _ := by simp only [←mul_pow,v,Nat.cast_mul]
end WP.V5.Spectral.CoefficientComposite
