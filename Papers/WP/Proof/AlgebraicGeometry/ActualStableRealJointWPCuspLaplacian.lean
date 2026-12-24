import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMinimum

/-! Planar Laplacian and local extrema in a punctured cusp coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

theorem second_dir {p : E → ℝ} {a : E} (h : ContDiffAt ℝ ∞ p a) (u v : E) :
    dir u (dir v p) a = fderiv ℝ (fderiv ℝ p) a u v := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let T := ContinuousLinearMap.apply ℝ ℝ v
  change fderiv ℝ (T ∘ fderiv ℝ p) a u = _
  rw [fderiv_comp _ T.differentiableAt hd, ContinuousLinearMap.fderiv]
  rfl

theorem planar (h : ContDiffAt ℝ ∞ f x) :
    Δ f x = dir 1 (dir 1 f) x + dir Complex.I (dir Complex.I f) x := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, second_dir h]
  rfl

theorem laplace_min (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hm : IsLocalMin f x) : 0 ≤ Δ f x := by
  have hn (u : ℂ) : 0 ≤ dir u (dir u f) x := by
    rw [← line_second h]
    have hs : ContDiff ℝ ∞ (ray x u) := by unfold ray; fun_prop
    have ht : Tendsto (ray x u) (𝓝 0) (𝓝 x) := by
      simpa only [ray_zero] using hs.continuous.tendsto 0
    apply second_at_min
    · change ∀ᶠ t in 𝓝 (0 : ℝ), f (ray x u 0) ≤ f (ray x u t)
      rw [ray_zero]
      exact ht.eventually hm
    apply ContDiffAt.comp _ _ hs.contDiffAt
    rw [ray_zero]
    exact h.self_of_nhds
  rw [planar h.self_of_nhds]
  exact add_nonneg (hn _) (hn _)

theorem laplace_max (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hm : IsLocalMax f x) : Δ f x ≤ 0 := by
  have hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (-f) y := h.mono fun _ hy => hy.neg
  have he := laplace_min hh hm.neg
  simpa only [laplacian_neg, Pi.neg_apply, neg_nonneg] using he

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
