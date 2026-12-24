import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatAll

/-! Verify every diagonal from genus eleven to twenty-three in the one-point estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

theorem checked (g N : ℕ) (hg : 11 ≤ g) (ht : g < 24) (hn : 4 ≤ N) (hl : N ≤ 3 * g - 1) :
    MassTest g N :=
  test_of_ok g N hg ht hn (ok_all g N hg ht hn hl)

open Progression

theorem finite_step (P : PsiTheory) (g : ℕ) (hg : 11 ≤ g) (ht : g < 24)
    (prev : ∀ j, 2 ≤ j → j < g → Valid P j) : Valid P g := by
  apply prior_box P (by omega)
  intro i v hi hv hn hthin
  let m := 3 * g - 1 - (i + v)
  have he : i + v + m = 3 * g - 1 := by omega
  have he' : 3 * g - 2 - m = i + v - 1 := by omega
  have ha := Bessel.cross_lower P (g := g) (m := m) (by omega) (by omega)
    (by rw [he']; exact hthin)
  rw [he'] at ha
  have low (j : ℕ) (hj : 1 ≤ j) (hl : j < g) : CrossLower P Bessel.T j := by
    rcases hj.eq_or_lt with rfl|hs
    · exact cross_genus_one P (Bessel.T_zero _) Bessel.T_one
    exact lower_valid P (by omega) (prev j hs hl)
  rw [show (-0.10 : ℝ) = -(1 / 10) by norm_num, show (0.24 : ℝ) = 6 / 25 by norm_num]
  exact middle_bounds P (by omega) hi hv he (checked g (i + v) hg ht (by omega) hn) low ha

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
