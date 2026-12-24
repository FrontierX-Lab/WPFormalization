import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefShortStep1

/-! Diagonal and paired convolution estimates in genus at least 24. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem short_cross_W_diag {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g h j m N : ℕ} {w f u : ℕ → ℝ}
    (hg : 24 ≤ g) (hh : 2 ≤ h) (hj : 2 ≤ j) (hs : h + j = g + 1)
    (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w)
    (hf : CrossRow T (crossWP h) (crossWA h) (crossU h) (3 * h - 2) f)
    (hu : CrossRow T (crossWP j) (crossWA j) (crossU j) (3 * j - 2) u) :
    crossDiag N w f u ≤
      (3 * h - 3 : ℝ) * crossU h * crossU j * (207 / 50 * crossShape T g m) := by
  have hp : 2 ≤ (h : ℝ) := by exact_mod_cast hh
  have ht : (h : ℝ) + j = g + 1 := by exact_mod_cast hs
  have hv : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  have hz : 1 ≤ 3 * (h : ℝ) - 3 := by linarith
  obtain ⟨ha, ha', _⟩ := cross_W_axes hh
  obtain ⟨hb, hb', _⟩ := cross_W_axes hj
  have hx := cross_W_exp hh hj hs rfl
  have he' : crossWA h + crossWA j = 3 * g - 27 / 20 := by unfold crossWA; linarith
  have hd : 3 * (h : ℝ) - 3 = ((3 * h - 2 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hy := cross_rows L ha hb hz hd ha' hb' (crossU_pos h).le (crossU_pos j).le
    (by omega : 3 * h - 2 + (3 * j - 2) = N + m) (by rw [he']; linarith) hw hf hu hx
  rw [he', mul_assoc _ _ (T _ _)] at hy
  exact hy.trans (mul_le_mul_of_nonneg_left (short_cross_W_scale L hg hm)
    (mul_nonneg (mul_nonneg (by linarith) (crossU_pos h).le) (crossU_pos j).le))

variable {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m N : ℕ} {w : ℕ → ℝ}
    {B W : ℕ → ℕ → ℝ}

include L

theorem short_cross_B_pair (hg : 24 ≤ g) (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w) (hb : CrossB T B g)
    (h : ℕ) (hh : h ∈ Finset.Icc 1 (g - 1)) :
    crossDiag N w (B h) (fun i => B (g - h) (i + 1)) ≤
      (if h ≤ g - h then 3 * h - 1 else 3 * (g - h : ℕ) - 2 : ℝ) *
        crossR h * crossR (g - h) * (151 / 50 * crossShape T g m) := by
  rw [Finset.mem_Icc] at hh
  have hf := hb h hh.1 (by omega)
  have hu := (hb (g - h) (by omega) (by omega)).next
  split
  · rename_i hj
    have hx := short_cross_B_diag L hg hh.1 hj (by omega) (by omega : 3 * h - 1 ≤ 3 * h)
      le_rfl (by omega : 3 * h + (3 * (g - h) - 1) = N + m) hm hw hf hu
    push_cast at hx
    exact hx
  · rename_i hj
    obtain ⟨hw', he'⟩ := cross_mirror hw (B h) (fun i => B (g - h) (i + 1))
    rw [he']
    have hx := short_cross_B_diag L hg (by omega : 1 ≤ g - h) (by omega : g - h ≤ h)
      (by omega) le_rfl (by omega : 3 * (g - h) - 1 ≤ 3 * (g - h))
      (by omega : 3 * (g - h) - 1 + 3 * h = N + m) hm hw' hu hf
    refine hx.trans (le_of_eq ?_)
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * (g - h))]
    push_cast
    ring

theorem short_cross_W_pair (hg : 24 ≤ g) (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w) (hu : CrossW T W g)
    (h : ℕ) (hh : h ∈ Finset.Icc 2 (g - 1)) :
    crossDiag N w (W h) (W (g + 1 - h)) ≤
      (3 * (min h (g + 1 - h) : ℕ) - 3 : ℝ) *
        crossU h * crossU (g + 1 - h) * (207 / 50 * crossShape T g m) := by
  rw [Finset.mem_Icc] at hh
  have hj : 2 ≤ g + 1 - h := by omega
  have hf := hu h hh.1 (by omega)
  have ht := hu (g + 1 - h) hj (by omega)
  rcases le_total h (g + 1 - h) with hh' | hh'
  · rw [min_eq_left hh']
    exact short_cross_W_diag L hg hh.1 hj (by omega) he hm hw hf ht
  obtain ⟨hw', he'⟩ := cross_mirror hw (W h) (W (g + 1 - h))
  rw [min_eq_right hh', he']
  exact (short_cross_W_diag L hg hj hh.1 (by omega) he hm hw' ht hf).trans (le_of_eq (by ring))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
