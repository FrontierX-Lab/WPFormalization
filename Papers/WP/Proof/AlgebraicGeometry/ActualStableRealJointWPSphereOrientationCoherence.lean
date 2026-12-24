import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationTurn

/-! A locally one-to-one planar coordinate has consistent orientation on every small ball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami

variable {f : ℂ → ℂ} {x y a : ℂ} {r : ℝ}

open scoped unitInterval

theorem turn_equal (hf : ContinuousOn f (ball a r)) (hi : InjOn f (ball a r))
    (hx : x ∈ ball a r) (hy : y ∈ ball a r) {m n : ℤ} (hm : turnAt f x m)
    (hn : turnAt f y n) : m = n := by
  obtain ⟨δ, hδ, hδr⟩ := exists_between (max_lt (mem_ball.mp hx) (mem_ball.mp hy))
  obtain ⟨hδx, hδy⟩ := max_lt_iff.mp hδ
  have hm' : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioo 0 (r - δ) := Ioo_mem_nhdsGT (sub_pos.mpr hδr)
  unfold turnAt at hm hn
  obtain ⟨s, ⟨⟨h₀, h₁⟩, hc, he, h⟩, hd, hk, h'⟩ :=
    ((hm'.and hm).and hn).exists
  let p (t : I) : ℂ := (1 - (t : ℝ)) • x + (t : ℝ) • y
  have hp (t : I) : p t ∈ ball a δ :=
    convex_ball a δ (mem_ball.mpr hδx) (mem_ball.mpr hδy)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  let g (t : I × Circle) : ℂ := p t.1 + t.2 * (s : ℂ)
  have hg (t : I × Circle) : g t ∈ ball a r := by
    have he' : dist (g t) (p t.1) = s := by
      simp [g, dist_eq_norm, Real.norm_of_nonneg h₀.le]
    exact mem_ball.mpr ((dist_triangle _ (p t.1) _).trans_lt
      (by rw [he']; linarith only [h₁, mem_ball.mp (hp t.1)]))
  have hq (t : I × Circle) := ball_subset_ball hδr.le (hp t.1)
  rw [← h, ← h']
  refine turn_homotopy (fun t => f (g t) - f (p t.1)) ?_ ?_ ?_ ?_
  · exact (hf.comp_continuous (show Continuous g from by unfold g p; fun_prop) hg).sub
      (hf.comp_continuous (by unfold p; fun_prop) hq)
  · intro t
    apply sub_ne_zero.mpr
    intro he'
    have ha := hi (hg t) (hq t) he'
    exact mul_ne_zero t.2.coe_ne_zero (Complex.ofReal_ne_zero.mpr h₀.ne')
      (add_left_cancel (ha.trans (add_zero _).symm))
  · intro z
    simp [g, p]
  intro z
  simp [g, p]

theorem determinant_same_sign (hf : ∀ z ∈ ball a r, DifferentiableAt ℝ f z)
    (hi : InjOn f (ball a r)) (hx : x ∈ ball a r) (hy : y ∈ ball a r)
    (hp : 0 < (fderiv ℝ f x).det) : 0 ≤ (fderiv ℝ f y).det := by
  by_contra! hm
  have hc (z) (hz : z ∈ ball a r) := (hf z hz).continuousAt
  have he := turn_equal (f := f) (fun z hz => (hc z hz).continuousWithinAt) hi hx hy
    (turn_direct (hf x hx) ((isOpen_ball.eventually_mem hx).mono hc) hp)
    (turn_reverse (hf y hy) ((isOpen_ball.eventually_mem hy).mono hc) hm)
  norm_num at he

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
