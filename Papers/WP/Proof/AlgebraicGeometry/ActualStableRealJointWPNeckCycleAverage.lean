import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFirst

/-! The first mode preserves uniform error and differentiability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


theorem firstMode_dist {f : ℝ → ℂ} (hf : Continuous f) {k : ℕ} (hk : 0 < k)
    (hp : Periodic f (k : ℝ)) {z : ℂ} {δ : ℝ} (hd : ∀ t, ‖f t - z * wave t‖ ≤ δ) :
    ‖firstMode f - z‖ ≤ δ := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h (t : ℝ) : ‖demod f t - z‖ ≤ δ := by
    rw [demod,div_sub' (wave_ne t),norm_div,wave_norm,div_one]
    rw [mul_comm (wave t)]
    exact hd t
  have he : firstMode f - z =
      (∫ t in (0 : ℝ)..(k : ℝ), demod f t - z) / ((k : ℝ) : ℂ) := by
    rw [firstMode_eq hf hk hp,intervalIntegral.integral_sub
      ((demod_continuous hf).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,Complex.real_smul,sub_div,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hk'.ne')]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk',div_le_iff₀ hk']
  simpa only [sub_zero,abs_of_pos hk'] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (k : ℝ))
      (f := fun t => demod f t - z) (fun t _ => h t)

theorem firstMode_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LocallyCompactSpace E] {x : E} {f : E → ℝ → ℂ}
    (hf : ∀ t, ContDiffAt ℝ 1 (uncurry f) (x, t))
    {k : ℕ} (hk : 0 < k) (hp : ∀ᶠ y in 𝓝 x, Continuous (f y) ∧ Periodic (f y) (k : ℝ)) :
    ContDiffAt ℝ 1 (fun y => firstMode (f y)) x := by
  have hd (t : ℝ) : ContDiffAt ℝ 1 (uncurry (fun y => demod (f y))) (x,t) := by
    have hx : ContDiffAt ℝ 1 (fun w : E × ℝ => wave w.2) (x,t) :=
      wave_regular.contDiffAt.comp (x,t) contDiffAt_snd
    change ContDiffAt ℝ 1 (fun p : E × ℝ => f p.1 p.2 / wave p.2) _
    simp only [div_eq_mul_inv]
    exact (hf t).mul (hx.inv (wave_ne t))
  have h := integral_regular (x := x) (k := (k : ℝ)) (by positivity) hd
  apply (h.div_const ((k : ℝ) : ℂ)).congr_of_eventuallyEq
  exact hp.mono fun _ hy => firstMode_eq hy.1 hk hy.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
