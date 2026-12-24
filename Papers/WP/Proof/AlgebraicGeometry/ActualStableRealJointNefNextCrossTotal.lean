import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossPairs

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

def crossBMass (g N : ℕ) (w : ℕ → ℝ) (B : ℕ → ℕ → ℝ) :=
  ∑ h ∈ Finset.Icc 1 (g - 1), crossDiag N w (B h) (fun i => B (g - h) (i + 1))

def crossWMass (g N : ℕ) (w : ℕ → ℝ) (W : ℕ → ℕ → ℝ) :=
  ∑ h ∈ Finset.Icc 2 (g - 1), crossDiag N w (W h) (W (g + 1 - h))

variable {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m N : ℕ} {w : ℕ → ℝ}
    {B W : ℕ → ℕ → ℝ}

theorem crossM_nonneg (g : ℕ) : 0 ≤ crossM g := by
  refine div_nonneg (Finset.sum_nonneg fun h hh => ?_) (crossU_pos _).le
  rw [Finset.mem_Icc] at hh
  have hp := crossR_pos hh.1
  have hq := crossR_pos (by omega : 1 ≤ g - h)
  refine mul_nonneg (mul_nonneg ?_ hp.le) hq.le
  split
  · linarith [show (1 : ℝ) ≤ h by exact_mod_cast hh.1]
  linarith [show (1 : ℝ) ≤ ((g - h : ℕ) : ℝ) by
    exact_mod_cast (show 1 ≤ g - h by omega)]

theorem crossT_nonneg (g : ℕ) : 0 ≤ crossT g := by
  refine div_nonneg (Finset.sum_nonneg fun h hh => ?_) (crossU_pos _).le
  rw [Finset.mem_Icc] at hh
  refine mul_nonneg (mul_nonneg ?_ (crossU_pos _).le) (crossU_pos _).le
  have h₀ : 2 ≤ min h (g + 1 - h) := by omega
  linarith [show (2 : ℝ) ≤ ((min h (g + 1 - h) : ℕ) : ℝ) from by exact_mod_cast h₀]

include L

theorem cross_B_total (hg : 30 ≤ g) (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w) (hb : CrossB T B g)
    {A : ℝ} (ha : crossU g * crossShape T g m ≤ A) :
    crossBMass g N w B ≤ 61 / 20 * crossM g * A := by
  refine (Finset.sum_le_sum (cross_B_pair L hg he hm hw hb)).trans ?_
  rw [← Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (by norm_num : 0 ≤ (61 / 20 : ℝ)) (crossM_nonneg g)))
  unfold crossM
  have hu := crossU_pos g
  exact le_of_eq (by field_simp)

theorem cross_W_total (hg : 30 ≤ g) (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w) (hu : CrossW T W g)
    {A : ℝ} (ha : crossU g * crossShape T g m ≤ A) :
    crossWMass g N w W ≤ 17 / 4 * crossT g * A := by
  refine (Finset.sum_le_sum (cross_W_pair L hg he hm hw hu)).trans ?_
  rw [← Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (by norm_num : 0 ≤ (17 / 4 : ℝ)) (crossT_nonneg g)))
  unfold crossT
  have ht := crossU_pos g
  exact le_of_eq (by field_simp)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
