import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropGenus

/-! Growth and scaling of both coefficient families in genus at least 24. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem short_cross_growth {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m : ℕ}
    (hg : 24 ≤ g) (hm : m ≤ 3 * g - 2) :
    T (crossTarget g + 13 / 50) m ≤ 3 / 2 * T (crossTarget g) m := by
  have h₀ : (24 : ℝ) ≤ g := by exact_mod_cast hg
  have h₁ : (m : ℝ) + 2 ≤ 3 * g := by
    exact_mod_cast (show m + 2 ≤ 3 * g by omega)
  have hp : 0 < crossTarget g := by unfold crossTarget; linarith
  have hh : 13 / 50 * (m : ℝ) ≤ 2 / 5 * crossTarget g := by
    unfold crossTarget
    linarith
  have he : crossTarget g + 13 / 50 =
      crossTarget g * (1 + 13 / 50 / crossTarget g) := by field_simp
  rw [he]
  exact (L.expand hp.le (le_add_of_nonneg_right (by positivity)) m).trans
    (mul_le_mul_of_nonneg_right (cross_exp_growth hp hh) (L.nonneg hp.le _))

theorem short_cross_B_scale {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m : ℕ}
    (hg : 24 ≤ g) (hm : m ≤ 3 * g - 5) :
    (1 - m / (3 * g - 1 : ℝ)) * T (crossTarget g) m ≤ 151 / 50 * crossShape T g m := by
  have hu : 24 ≤ (g : ℝ) := by exact_mod_cast hg
  have hv : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  rw [crossShape, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (L.nonneg (by unfold crossTarget; linarith) _)
  unfold crossLow
  exact cross_linear (by linarith) (by linarith) (by linarith) (by linarith)

theorem short_cross_W_scale {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m : ℕ}
    (hg : 24 ≤ g) (hm : m ≤ 3 * g - 5) :
    (1 - m / (3 * g - 27 / 20 : ℝ)) * T (crossTarget g + 13 / 50) m ≤
      207 / 50 * crossShape T g m := by
  have hu : 24 ≤ (g : ℝ) := by exact_mod_cast hg
  have hv : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  have hr : 1 - m / (3 * g - 27 / 20 : ℝ) ≤ 69 / 25 * crossLow g m :=
    by unfold crossLow; exact cross_linear (by linarith) (by linarith) (by linarith) (by linarith)
  have he := short_cross_growth L hg (by omega : m ≤ 3 * g - 2)
  have hp : 0 ≤ 1 - m / (3 * g - 27 / 20 : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by linarith : 0 < 3 * (g : ℝ) - 27 / 20)).mpr (by linarith))
  refine (mul_le_mul hr he (L.nonneg (by unfold crossTarget; linarith) _) (hp.trans hr)).trans ?_
  unfold crossShape
  exact le_of_eq (by ring)

theorem short_cross_B_diag {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g h j m d e N : ℕ} {w f u : ℕ → ℝ}
    (hg : 24 ≤ g) (hh : 1 ≤ h) (hj : h ≤ j) (hs : h + j = g)
    (hd : 3 * h - 1 ≤ d) (hd' : d ≤ 3 * h)
    (he : d + e = N + m) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w)
    (hf : CrossRow T (crossBP h) (crossBA h) (crossR h) d f)
    (hu : CrossRow T (crossBP j) (crossBA j) (crossR j) e u) :
    crossDiag N w f u ≤
      ((d : ℝ) - 1) * crossR h * crossR j * (151 / 50 * crossShape T g m) := by
  have hp : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hq : (d : ℝ) ≤ 3 * h := by exact_mod_cast hd'
  have hr : 3 * (h : ℝ) ≤ d + 1 := by exact_mod_cast (show 3 * h ≤ d + 1 by omega)
  have ht : (h : ℝ) + j = g := by exact_mod_cast hs
  have hv : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  have hz : 1 ≤ (d : ℝ) - 1 := by linarith
  obtain ⟨ha, ha', _⟩ := cross_B_axes hh
  obtain ⟨hb, hb', _⟩ := cross_B_axes (hh.trans hj)
  have hx := cross_B_exp hh hj hs (by linarith : 3 * (h : ℝ) - 2 ≤ d - 1) (by linarith)
  have hR := crossR_pos hh
  have hS := crossR_pos (hh.trans hj)
  have he' : crossBA h + crossBA j = 3 * g - 1 := by unfold crossBA; linarith
  have hy := cross_rows L ha hb hz rfl ha' hb' hR.le hS.le he
    (by rw [he']; linarith) hw hf hu hx
  rw [he', mul_assoc _ _ (T _ _)] at hy
  exact hy.trans (mul_le_mul_of_nonneg_left (short_cross_B_scale L hg hm)
    (mul_nonneg (mul_nonneg (by linarith) hR.le) hS.le))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
