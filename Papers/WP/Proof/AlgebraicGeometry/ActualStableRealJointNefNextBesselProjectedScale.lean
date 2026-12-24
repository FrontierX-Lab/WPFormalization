import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselProjectedBounds

/-! Convert both differential inequalities into the exact linear factors for W. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

variable {g n : ℕ} {U : PowerSeries ℝ}

def UpperLaw (g : ℕ) (U : PowerSeries ℝ) (n : ℕ) :=
  ∀ j < n, cf j (derivative (K 1 * U)) ≤ B * crossWP g * cf j (P 1 * (K 1 * U))

theorem W_upper (hg : 2 ≤ g) (hn : n ≤ 3 * g - 4) (hs : UpperLaw g U n) :
    cf n (K 0 * U) ≤ cf 0 U * (1 - (n : ℝ) / crossWA g) * T (crossWP g) n := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hp : 0 ≤ crossWP g := by unfold crossWP; linarith
  have hr : 0 < crossWA g := by unfold crossWA; linarith
  have hn' : (n : ℝ) + 4 ≤ 3 * g := by exact_mod_cast (show n + 4 ≤ 3 * g by omega)
  have h₀ : 0 ≤ 1 - (n : ℝ) / crossWA g := by
    rw [sub_nonneg, div_le_iff₀ hr, one_mul]
    unfold crossWA
    linarith
  have hv := upper_model hp hs
  rw [V_zero] at hv
  rw [mul_comm (cf 0 U), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv h₀)
  cases n with
  | zero => simp [V_zero]
  | succ n => exact W_upper_step hr (by unfold crossWA crossWP; ring) (hs n (by omega))

theorem Controlled.W_lower (he : Controlled g U n) (hg : 2 ≤ g)
    (hn : n ≤ 3 * g - 4)
    (hw : ∀ j < n, 0 ≤ cf j (K 0 * U))
    (hu : ∀ i j, i ≤ j → j < n → cf i U ≤ cf j U) :
    cf 0 U * crossShape T g n ≤ cf n (K 0 * U) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 0 < 3 * (g : ℝ) - 147 / 40 := by linarith
  have hn' : (n : ℝ) + 4 ≤ 3 * g := by exact_mod_cast (show n + 4 ≤ 3 * g by omega)
  have h₀ : 0 ≤ crossLow g n := by
    rw [crossLow, sub_nonneg, div_le_iff₀ hr, one_mul]
    linarith
  rw [crossShape, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (he.V_bounds hg hw hu).1 h₀).trans ?_
  cases n with
  | zero => simp [V_zero, crossLow]
  | succ n =>
    exact W_lower_step hr (by unfold crossTarget; ring) (he.step hw hu n (by omega)).1

theorem Controlled.W_upper (he : Controlled g U n) (hg : 2 ≤ g)
    (hn : n ≤ 3 * g - 4)
    (hw : ∀ j < n, 0 ≤ cf j (K 0 * U))
    (hu : ∀ i j, i ≤ j → j < n → cf i U ≤ cf j U) :
    cf n (K 0 * U) ≤ cf 0 U * (1 - (n : ℝ) / crossWA g) * T (crossWP g) n :=
  Bessel.W_upper hg hn fun j hj => (he.step hw hu j hj).2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
