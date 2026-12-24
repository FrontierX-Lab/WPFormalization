import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleHalfPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleBarrier

/-! Directional comparison of the logarithms of two constant-curvature metrics. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {x : E}

theorem ray_comparison (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : E)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f x - g x ≤ f (ray x u t) - g (ray x u t)) :
    dir u (dir u g) x ≤ dir u (dir u f) x := by
  let F := f ∘ ray x u
  let G := g ∘ ray x u
  have hs : ContDiff ℝ ∞ (ray x u) := by unfold ray; fun_prop
  have hF : ContDiff ℝ ∞ F := hf.comp hs
  have hG : ContDiff ℝ ∞ G := hg.comp hs
  have hp : IsLocalMin (F - G) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), F 0 - G 0 ≤ F t - G t
    simpa only [F, G, Function.comp_apply, ray_zero] using hm
  have he := second_at_min hp (hF.sub hG).contDiffAt
  have ht : deriv (F - G) = deriv F - deriv G := by
    funext t
    exact (((hF.differentiable (by simp)) t).hasDerivAt.sub
      ((hG.differentiable (by simp)) t).hasDerivAt).deriv
  have h₂ (p : ℝ → ℝ) (h : ContDiff ℝ ∞ p) : DifferentiableAt ℝ (deriv p) 0 :=
    (h.contDiffAt.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  rw [ht, ((h₂ _ hF).hasDerivAt.sub (h₂ _ hG).hasDerivAt).deriv] at he
  rw [← line_second (Eventually.of_forall fun _ => hg.contDiffAt),
    ← line_second (Eventually.of_forall fun _ => hf.contDiffAt)]
  exact sub_nonneg.mp he

theorem laplace_eq (hf : ContDiff ℝ ∞ f) {u v : E}
    (he : Equation (u, v) (asComplex f) x) :
    dir u (dir u f) x + dir v (dir v f) x = 4 * Real.exp (f x) := by
  have h := he.2.2.self_of_nhds
  rw [expansion (asComplex_smooth hf.contDiffAt), rd_comm u v (asComplex_smooth hf.contDiffAt),
    sub_self, mul_zero, add_zero, rd_real_twice hf, rd_real_twice hf, area_ofReal] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact (div_eq_iff (by norm_num : (4 : ℂ) ≠ 0)).mp h |>.trans (mul_comm _ _)

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
