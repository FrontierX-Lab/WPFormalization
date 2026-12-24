import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossDiag

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

def CrossB (T : ℝ → ℕ → ℝ) (B : ℕ → ℕ → ℝ) (g : ℕ) :=
  ∀ h, 1 ≤ h → h < g → CrossRow T (crossBP h) (crossBA h) (crossR h) (3 * h) (B h)

def CrossW (T : ℝ → ℕ → ℝ) (W : ℕ → ℕ → ℝ) (g : ℕ) :=
  ∀ h, 2 ≤ h → h < g → CrossRow T (crossWP h) (crossWA h) (crossU h) (3 * h - 2) (W h)

variable {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m N : ℕ} {w : ℕ → ℝ}
    {B W : ℕ → ℕ → ℝ}

include L

theorem cross_B_pair (hg : 30 ≤ g) (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w) (hb : CrossB T B g)
    (h : ℕ) (hh : h ∈ Finset.Icc 1 (g - 1)) :
    crossDiag N w (B h) (fun i => B (g - h) (i + 1)) ≤
      (if h ≤ g - h then 3 * h - 1 else 3 * (g - h : ℕ) - 2 : ℝ) *
        crossR h * crossR (g - h) * (61 / 20 * crossShape T g m) := by
  rw [Finset.mem_Icc] at hh
  have hf := hb h hh.1 (by omega)
  have hu := (hb (g - h) (by omega) (by omega)).next
  split
  · rename_i hj
    have hx := cross_B_diag L hg hh.1 hj (by omega) (by omega : 3 * h - 1 ≤ 3 * h)
      le_rfl (by omega : 3 * h + (3 * (g - h) - 1) = N + m) hm hw hf hu
    push_cast at hx
    exact hx
  · rename_i hj
    obtain ⟨hw', he'⟩ := cross_mirror hw (B h) (fun i => B (g - h) (i + 1))
    rw [he']
    have hx := cross_B_diag L hg (by omega : 1 ≤ g - h) (by omega : g - h ≤ h)
      (by omega) le_rfl (by omega : 3 * (g - h) - 1 ≤ 3 * (g - h))
      (by omega : 3 * (g - h) - 1 + 3 * h = N + m) hm hw' hu hf
    refine hx.trans (le_of_eq ?_)
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * (g - h))]
    push_cast
    ring

theorem cross_W_pair (hg : 30 ≤ g) (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w) (hu : CrossW T W g)
    (h : ℕ) (hh : h ∈ Finset.Icc 2 (g - 1)) :
    crossDiag N w (W h) (W (g + 1 - h)) ≤
      (3 * (min h (g + 1 - h) : ℕ) - 3 : ℝ) *
        crossU h * crossU (g + 1 - h) * (17 / 4 * crossShape T g m) := by
  rw [Finset.mem_Icc] at hh
  have hj : 2 ≤ g + 1 - h := by omega
  have hf := hu h hh.1 (by omega)
  have ht := hu (g + 1 - h) hj (by omega)
  rcases le_total h (g + 1 - h) with hh' | hh'
  · rw [min_eq_left hh']
    exact cross_W_diag L hg hh.1 hj (by omega) he hm hw hf ht
  obtain ⟨hw', he'⟩ := cross_mirror hw (W h) (W (g + 1 - h))
  rw [min_eq_right hh', he']
  exact (cross_W_diag L hg hj hh.1 (by omega) he hm hw' ht hf).trans (le_of_eq (by ring))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
