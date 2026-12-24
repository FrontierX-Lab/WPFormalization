import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselProjected
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossScale

/-! Finite bounds for the projected row with the exponents used by the convolution estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

variable {g n : ℕ} {U : PowerSeries ℝ}

def Controlled (g : ℕ) (U : PowerSeries ℝ) (n : ℕ) : Prop :=
  ∀ j < n, -(1 / 15) * cf j U ≤ cf j (deltaSeries g U) ∧
    cf j (deltaSeries g U) ≤ 0.16 * cf j U

theorem Controlled.step (he : Controlled g U n)
    (hw : ∀ j < n, 0 ≤ cf j (K 0 * U))
    (hu : ∀ i j, i ≤ j → j < n → cf i U ≤ cf j U) (j : ℕ) (hj : j < n) :
    B * crossTarget g * cf j (P 1 * (K 1 * U)) ≤ cf j (derivative (K 1 * U)) ∧
    cf j (derivative (K 1 * U)) ≤ B * crossWP g * cf j (P 1 * (K 1 * U)) := by
  have ha : crossTarget g = 2 * (g : ℝ) - 2.45 := by unfold crossTarget; ring
  have hb : crossWP g = 2 * (g : ℝ) - 1.45 := by unfold crossWP; ring
  rw [ha, hb]
  exact V_step (fun _ hi => hw _ (hi.trans_lt hj)) (fun _ hi => hu _ _ hi hj)
    (fun _ hi => he _ (hi.trans_lt hj))

theorem Controlled.V_bounds (he : Controlled g U n) (hg : 2 ≤ g)
    (hw : ∀ j < n, 0 ≤ cf j (K 0 * U))
    (hu : ∀ i j, i ≤ j → j < n → cf i U ≤ cf j U) :
    cf 0 U * T (crossTarget g) n ≤ cf n (K 1 * U) ∧
      cf n (K 1 * U) ≤ cf 0 U * T (crossWP g) n := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hl : 0 ≤ crossTarget g := by unfold crossTarget; linarith
  have hh : 0 ≤ crossWP g := by unfold crossWP; linarith
  have h₁ := lower_model hl (fun _ hj => (he.step hw hu _ hj).1)
  have h₂ := upper_model hh (fun _ hj => (he.step hw hu _ hj).2)
  rw [V_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem W_lower_step {p r : ℝ} (hr : 0 < r) (hp : r = 3 / 2 * p)
    (h : B * p * cf n (P 1 * (K 1 * U)) ≤ cf n (derivative (K 1 * U))) :
    (1 - ((n + 1 : ℕ) : ℝ) / r) * cf (n + 1) (K 1 * U) ≤ cf (n + 1) (K 0 * U) := by
  rw [V_mul, coeff_derivative] at h
  rw [W_coeff, sub_mul, one_mul, sub_le_sub_iff_left, div_mul_eq_mul_div _ r,
    le_div_iff₀ hr,
    hp, Nat.cast_add, Nat.cast_one]
  linarith

theorem W_upper_step {p r : ℝ} (hr : 0 < r) (hp : r = 3 / 2 * p)
    (h : cf n (derivative (K 1 * U)) ≤ B * p * cf n (P 1 * (K 1 * U))) :
    cf (n + 1) (K 0 * U) ≤ (1 - ((n + 1 : ℕ) : ℝ) / r) * cf (n + 1) (K 1 * U) := by
  rw [V_mul, coeff_derivative] at h
  rw [W_coeff, sub_mul, one_mul, sub_le_sub_iff_left, div_mul_eq_mul_div _ r,
    div_le_iff₀ hr,
    hp, Nat.cast_add, Nat.cast_one]
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
