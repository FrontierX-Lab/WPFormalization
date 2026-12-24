import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRegularUnit

/-! The constant Fourier coefficient for a compact orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


def timeMean (f : ℝ → ℂ) :=
  (∫ s in (0 : ℝ)..(selectPeriod f : ℝ), f s) / ((selectPeriod f : ℝ) : ℂ)

theorem timeMean_eq {f : ℝ → ℂ} (hf : Continuous f) {k : ℕ} (hk : 0 < k)
    (hp : Periodic f (k : ℝ)) :
    timeMean f = (∫ s in (0 : ℝ)..(k : ℝ), f s) / ((k : ℝ) : ℂ) := by
  have h : 0 < selectPeriod f ∧ Periodic f (selectPeriod f : ℝ) :=
    Classical.epsilon_spec (show ∃ i : ℕ, 0 < i ∧ Periodic f (i : ℝ) from ⟨k,hk,hp⟩)
  exact unique_integral_complex hf (by exact_mod_cast h.1) (by exact_mod_cast hk) h.2 hp

theorem timeMean_shift {f : ℝ → ℂ} (hf : Continuous f) {k : ℕ} (hk : 0 < k)
    (hp : Periodic f (k : ℝ)) (t : ℝ) :
    timeMean (fun s => f (s + t)) = timeMean f := by
  have h' : Periodic (fun s => f (s+t)) (k : ℝ) := fun s => by
    change f (s + k + t) = f (s+t)
    rw [add_right_comm,hp (s+t)]
  have hc : Continuous (fun s => f (s+t)) := hf.comp (continuous_id.add continuous_const)
  rw [timeMean_eq hc hk h',timeMean_eq hf hk hp,shift_integral_complex hp]

theorem timeMean_dist {f : ℝ → ℂ} (hf : Continuous f) {k : ℕ} (hk : 0 < k)
    (hp : Periodic f (k : ℝ)) {z : ℂ} {δ : ℝ} (hd : ∀ t, ‖f t - z‖ ≤ δ) :
    ‖timeMean f - z‖ ≤ δ := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : timeMean f - z =
      (∫ t in (0 : ℝ)..(k : ℝ), f t - z) / ((k : ℝ) : ℂ) := by
    rw [timeMean_eq hf hk hp,intervalIntegral.integral_sub
      (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,Complex.real_smul,sub_div,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hk'.ne')]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk',div_le_iff₀ hk']
  simpa only [sub_zero,abs_of_pos hk'] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (k : ℝ))
      (f := fun t => f t - z) (fun t _ => hd t)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
