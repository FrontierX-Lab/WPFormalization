import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleTime

/-! A smooth cutoff of a moving orbit average. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


def clip (z : ℂ) : ℝ := Real.smoothTransition (2 * z.re - 1 / 2)

theorem clip_mem (z : ℂ) : clip z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem clip_regular : ContDiff ℝ 1 clip := by
  have h : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul h).sub contDiff_const)

theorem clip_zero {z : ℂ} (h : ‖z - 0‖ ≤ 1 / 4) : clip z = 0 := by
  rw [sub_zero] at h
  exact Real.smoothTransition.zero_of_nonpos
    (by linarith [le_abs_self z.re,Complex.abs_re_le_norm z])

theorem clip_one {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 4) : clip z = 1 := by
  have h' := (Complex.abs_re_le_norm (z-1)).trans h
  rw [Complex.sub_re,Complex.one_re] at h'
  exact Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp h').1])

theorem clipped_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [LocallyCompactSpace E] {x : E} {f : E → ℝ → ℂ}
    (hf : ∀ t, ContDiffAt ℝ 1 (uncurry f) (x, t))
    {k : ℕ} (hk : 0 < k) (hp : ∀ᶠ y in 𝓝 x, Continuous (f y) ∧ Periodic (f y) (k : ℝ)) :
    ContDiffAt ℝ 1 (fun y => (clip (timeMean (f y)) : ℂ)) x := by
  have h := integral_regular (x := x) (k := (k : ℝ)) (by positivity) hf
  have hd : ContDiffAt ℝ 1 (fun y => timeMean (f y)) x := by
    apply (h.div_const ((k : ℝ) : ℂ)).congr_of_eventuallyEq
    exact hp.mono fun _ hy => timeMean_eq hy.1 hk hy.2
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (clip_regular.contDiffAt.comp x hd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
