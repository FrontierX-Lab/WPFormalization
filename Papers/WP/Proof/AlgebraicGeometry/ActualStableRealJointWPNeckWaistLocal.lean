import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistWinding

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

theorem zeroWinding_local {Z : Type} [TopologicalSpace Z] (z : Z) (f : Z → ℝ → ℂ)
    (hf : Continuous (uncurry f)) (hn : ∀ y a, f y a ≠ 0)
    (hp : ∀ y, ∃ k : ℕ, 0 < k ∧ ∀ᶠ w in 𝓝 y, Periodic (f w) (k : ℝ)) :
    ∀ᶠ y in 𝓝 z, ZeroWinding (f y) ↔ ZeroWinding (f z) := by
  let g := fun y a => f y a * wave a
  have hg : Continuous (uncurry g) := hf.mul (wave_regular.continuous.comp continuous_snd)
  have hp' (y) (k : ℕ) (h : Periodic (f y) (k : ℝ)) : Periodic (g y) (k : ℝ) :=
    fun a => by simp only [g,h a,wave_period k a]
  have hl (y) : ∃ H : ℝ → ℂ, Continuous H ∧ ∀ a, Complex.exp (H a) = g y a := by
    obtain ⟨k,_,h⟩ := hp y
    obtain ⟨H,_,hc,he,_⟩ := periodic_log (hg.comp (f := fun a => (y,a))
      (continuous_const.prodMk continuous_id)) (fun a => mul_ne_zero (hn y a) (wave_ne _))
      (hp' y k h.self_of_nhds)
    exact ⟨H,hc,he⟩
  choose H hc he using hl
  have h := continuous_increments H hc (by simp only [he]; exact hg)
  obtain ⟨k,hk,hp₀⟩ := hp z
  have hd : Continuous (fun y => drift (H y) k) :=
    ((Complex.continuous_im.comp (h.comp
      (continuous_id.prodMk (continuous_const (y := (k : ℝ)))))).div_const _).sub continuous_const
  have hiff (y) (hy : Periodic (f y) (k : ℝ)) : ZeroWinding (f y) ↔ drift (H y) k = 0 :=
    (zeroWinding_iff hk hy).trans (unitWinding_iff (hc y) (he y)
      (by exact_mod_cast hk) (hp' y k hy))
  by_cases hx : drift (H z) k = 0
  · have ht : |drift (H z) k| < 1 := by simp [hx]
    filter_upwards [hp₀,hd.abs.continuousAt.eventually (gt_mem_nhds ht)] with y hy hy'
    exact iff_of_true ((hiff _ hy).mpr (drift_tiny (he y) (hp' _ _ hy) hy'))
      ((hiff _ hp₀.self_of_nhds).mpr hx)
  filter_upwards [hp₀,hd.continuousAt.eventually_ne hx] with y hy hy'
  exact iff_of_false (mt (hiff _ hy).mp hy') (mt (hiff _ hp₀.self_of_nhds).mp hx)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
