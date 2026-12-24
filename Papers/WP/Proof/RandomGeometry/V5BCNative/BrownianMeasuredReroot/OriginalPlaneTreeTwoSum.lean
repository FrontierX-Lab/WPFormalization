import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoCost

/-! The depth margin and the entrance length depend only on the number of prescribed walls. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

def margin (n : ℕ) : ℕ := 2 * entrance n + 2

theorem margin_bound (n : ℕ) : 4 / ((margin n : ℝ) + 2) ≤ bonus n / 32 := by
  have hh := entrance_bound n
  rw [div_le_iff₀ (by positivity)] at hh ⊢
  unfold margin
  push_cast
  linarith only [hh]

theorem abnormal_cost {D h : ℤ} (n H : ℕ) (hh : 0 < h)
    (hm : margin n ≤ H) (hd : h + H ≤ D) (F : Finset Forest)
    (hf : ∀ t ∈ F, floorLabel t 0 ≤ -D ∧
      ¬Flat t 0 (-(margin n : ℤ) - 1) (-(H : ℤ)) (margin n + 1)) :
    (∑ t ∈ F, treeWeight t) ≤ bonus n / (4 * (h : ℝ) ^ 2) := by
  have hc := flat_cost hh.le (margin n) (margin n) (H - margin n) (by omega : _ ≤ D) F
    (by rw [show -(margin n : ℤ) - (H - margin n : ℕ) = -(H : ℤ) by omega]; exact hf)
  have h₀ : 0 < (h : ℝ) := by exact_mod_cast hh
  have hr : hitMass h ≤ 4 / (h : ℝ) ^ 2 := by
    rw [hit_formula hh.le]
    gcongr
    nlinarith
  have hu := mul_le_mul (add_le_add (margin_bound n) (margin_bound n)) hr
    (hit_nonneg h) (by have := bonus_pos n; positivity)
  have hp := mul_nonneg (show 0 ≤ 4 / ((margin n : ℝ) + (H - margin n : ℕ) + 2) by positivity)
    (hit_nonneg h)
  refine (le_add_of_nonneg_right hp).trans (hc.trans (hu.trans ?_))
  exact le_of_eq (by ring_nf)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
