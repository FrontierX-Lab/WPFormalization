import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EndpointPower

/-- The R.11 power cancellation, before substituting the actual endpoint
functions. In particular the zero exponent sector p=1,h=v=0 is retained. -/
theorem cancel (K ε z ρ : ℝ) (hK : 1 ≤ K) (hε : 0 < ε)
    (hz : 0 ≤ z) (hρ : 0 ≤ ρ)
    (hzu : z ≤ K * Real.rpow ε (5/4 : ℝ))
    (hρu : ρ ≤ K * Real.rpow ε (1/2 : ℝ))
    (h v p r : ℕ) (hp : 1 ≤ p) (hr : 2*v+p ≤ r) :
    z ^ (2*(h+v)+p-1) * Real.rpow ρ (((p : ℝ)-1)/2) ≤
      (K^2) ^ (h+r) * Real.rpow ε
        ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+(3/2 : ℝ)*((p : ℝ)-1)) := by
  let j : ℕ := 2*(h+v)+p-1
  let q : ℝ := ((p : ℝ)-1)/2
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans hK
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 ≤ q := by dsimp [q];linarith
  have hqp : q ≤ (p : ℝ) := by dsimp [q];linarith
  have hj : j+p ≤ 2*(h+r) := by dsimp [j];omega
  have hjcast : (j : ℝ) = 2*((h : ℝ)+(v : ℝ))+(p : ℝ)-1 := by
    dsimp [j]
    rw [Nat.cast_sub (by omega : 1 ≤ 2*(h+v)+p)]
    push_cast
    ring
  have hcoef : K^j * Real.rpow K q ≤ (K^2)^(h+r) := by
    have hkp : Real.rpow K q ≤ K^p := by
      calc
        _ ≤ Real.rpow K (p : ℝ) := Real.rpow_le_rpow_of_exponent_le hK hqp
        _ = _ := Real.rpow_natCast K p
    calc
      _ ≤ K^j * K^p := mul_le_mul_of_nonneg_left hkp (pow_nonneg hK0 _)
      _ = K^(j+p) := (pow_add _ _ _).symm
      _ ≤ K^(2*(h+r)) := pow_le_pow_right₀ hK hj
      _ = _ := pow_mul _ _ _
  have hα : (Real.rpow ε (5/4 : ℝ))^j =
      Real.rpow ε ((5/4 : ℝ)*(j : ℝ)) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast,← Real.rpow_mul hε.le]
  have hβ : Real.rpow (Real.rpow ε (1/2 : ℝ)) q =
      Real.rpow ε ((1/2 : ℝ)*q) := (Real.rpow_mul hε.le _ _).symm
  have hpower : (Real.rpow ε (5/4 : ℝ))^j *
      Real.rpow (Real.rpow ε (1/2 : ℝ)) q =
      Real.rpow ε ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+
        (3/2 : ℝ)*((p : ℝ)-1)) := by
    rw [hα,hβ]
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add hε]
    congr 1
    rw [hjcast]
    dsimp [q]
    ring
  change z^j * Real.rpow ρ q ≤ _
  calc
    _ ≤ (K * Real.rpow ε (5/4 : ℝ))^j *
        Real.rpow (K * Real.rpow ε (1/2 : ℝ)) q :=
      mul_le_mul (pow_le_pow_left₀ hz hzu j) (Real.rpow_le_rpow hρ hρu hq)
        (Real.rpow_nonneg hρ _)
        (pow_nonneg (mul_nonneg hK0 (Real.rpow_nonneg hε.le _)) _)
    _ = (K^j * Real.rpow K q) *
        ((Real.rpow ε (5/4 : ℝ))^j * Real.rpow (Real.rpow ε (1/2 : ℝ)) q) := by
      simp only [Real.rpow_eq_pow]
      rw [mul_pow,Real.mul_rpow hK0 (Real.rpow_nonneg hε.le _)]
      ring
    _ = (K^j * Real.rpow K q) *
        Real.rpow ε ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+
          (3/2 : ℝ)*((p : ℝ)-1)) := by rw [hpower]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hε.le _)

end WP.V5.DenseGeometry.EndpointPower
