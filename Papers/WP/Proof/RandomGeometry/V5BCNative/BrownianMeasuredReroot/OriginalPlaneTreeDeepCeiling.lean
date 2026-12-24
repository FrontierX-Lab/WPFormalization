import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepPower

/-! An affine barrier between the half level and the ceiling gains
an additional inverse power at the entrance. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {d x g : ℤ} {P : Forest → Prop} {W : ℝ}

theorem loadAt_affine (hw : 0 ≤ W) (ht : ∀ n, restrictedTotal P n ≤ W)
    (hd : 0 < d) (n : ℕ) (hx : d ≤ x) (hu : x ≤ 2 * d) (hg : 0 ≤ g) :
    loadAt (2 * d) P n x g ≤
      steepConstant * W * steep d / d * (2 * (d : ℝ) - x) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp := mul_nonneg (mul_nonneg steepConstant_pos.le hw) (steep_pos hd.le).le
  induction n generalizing x g with
  | zero =>
    simp only [loadAt, trees, Finset.sum_empty]
    exact mul_nonneg (div_nonneg hp hd'.le) (sub_nonneg.mpr (by exact_mod_cast hu))
  | succ n ih =>
    rcases hx.eq_or_lt with rfl | hx
    · refine (loadAt_power hw ht _ _ hd.le hg).trans_eq ?_
      field_simp
      ring
    rcases hu.eq_or_lt with rfl | hu
    · rw [loadAt_top (by omega) le_rfl]
      push_cast
      simp
    refine loadAt_advance (by omega) hu hg
      (ih (by omega) (by omega) (le_max_left _ _)) (ih hx.le hu.le hg)
      (ih (by omega) (by omega) (by omega)) ?_
      (by simpa using permits_le n x g : permits n x g ≤ 6 - 0)
    push_cast
    exact le_of_eq (by ring)

theorem loadAt_entrance (hw : 0 ≤ W) (ht : ∀ n, restrictedTotal P n ≤ W)
    (hd : 0 < d) (n : ℕ) :
    loadAt (2 * d) P n (2 * d - 1) 0 ≤ steepConstant * W * steep d / d := by
  refine (loadAt_affine hw ht hd n (show d ≤ 2 * d - 1 by omega)
    (by omega) (le_refl 0)).trans_eq ?_
  push_cast
  ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
