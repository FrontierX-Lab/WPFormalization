import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselLinkRow

/-! Upper bound for the ordinary row, including its final unmarked term. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

open WP.External Progression
variable (P : PsiTheory) {g m k i : ℕ}
local notation "U₀" => PowerSeries.mk (row P g)

theorem row_upper_bound (hg : 2 ≤ g) (hm : m + 1 < 3 * g - 2)
    (hb : Box P g 1 (-0.10) (1 / 3)) :
    cf m (deltaSeries g U₀) ≤ 0.23 * cf m (U₀) := by
  have h := (row_bounds P (m := m) hg (by omega) hb).2
  rw [coeff_mk] at h ⊢
  linarith [row_positive P hg m]

theorem q_upper (hg : 2 ≤ g) (hi : 2 ≤ i) (hd : i ≤ 3 * g)
    (hb : Box P g 1 (-0.10) (1 / 3)) (hz : Box P g 0 (-0.10) 1) :
    Progression.q P g (i - 2) ≤
      (if i = 2 then 3 else 1) * crossU g * T (crossBP g) (3 * g - i) := by
  have hq : Progression.q P g (i - 2) = cf (3 * g - i) (U₀) := by
    rw [coeff_mk, row, show 3 * g - 2 - (3 * g - i) = i - 2 by omega]
    rfl
  have hp : crossBP g = 2 * (g : ℝ) - 0.77 := by
    rw [crossBP, ite_eq_right (show g ≠ 1 by omega)]
    ring
  rw [hq, hp, ← row_base P hg]
  by_cases he : i = 2
  · rw [ite_eq_left he, he, show 3 * g - 2 = 3 * g - 3 + 1 by omega]
    refine U_end hg ?_ (fun j hj => row_upper_bound P hg (by omega) hb) ?_
    · intro j _
      rw [coeff_mk]
      exact (row_positive P hg j).le
    have h := (row_bounds P (m := 3 * g - 3) hg (by omega) hz).2
    rw [mul_one] at h
    exact h
  rw [ite_eq_right he, one_mul]
  exact U_upper hg (fun j hj => row_upper_bound P hg (by omega) hb)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
