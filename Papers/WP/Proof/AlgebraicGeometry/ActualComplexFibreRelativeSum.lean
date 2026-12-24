import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeCompact

/-! Finite sums of Hessians on the total space and on the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι] {f : ι → E → ℝ}

theorem dir_sum (h : ∀ i y, DifferentiableAt ℝ (f i) y) (u : E) :
    dir u (∑ i, f i) = ∑ i, dir u (f i) := by
  funext x
  unfold dir
  rw [fderiv_sum (fun i _ => h i x)]
  simp

theorem hessian_sum (J : E → E) (h : ∀ i y, DifferentiableAt ℝ (f i) y)
    (k : ∀ i y a, DifferentiableAt ℝ (dir a (f i)) y) (u v x : E) :
    hessian J (∑ i, f i) u v x = ∑ i, hessian J (f i) u v x := by
  simp only [hessian, dir_sum h, dir_sum (fun i y => k i y _),
    Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]

variable {J : E →L[ℝ] E} {A : Form (E × ℂ)} {w : ι → E × ℂ → ℝ}
   {g : E × ℂ → ℝ} {p : E × ℂ}

theorem wedge_unity (h : ∀ i, ContDiff ℝ ∞ (w i)) (hg : ContDiff ℝ ∞ g)
    (he : (∑ i, w i) =ᶠ[𝓝 p] 1) (u v : E) :
    ∑ i, wedge J (w i * g) A u v p = wedge J g A u v p := by
  have hs (i : ι) := (h i).mul hg
  have hh : (∑ i, w i * g) =ᶠ[𝓝 p] g := by
    rw [← Finset.sum_mul]
    exact (he.mul EventuallyEq.rfl).trans (EventuallyEq.of_eq (one_mul _))
  have hu (r s : E × ℂ) :
      hessian (product J) g r s p = ∑ i, hessian (product J) (w i * g) r s p :=
    (congr _ hh r s).symm.trans (hessian_sum _ (fun i => (hs i).differentiable (by simp))
      (fun i y t => (smooth_dir (hs i) t).differentiable (by simp) y) _ _ _)
  simp only [wedge, twoTwo, hu, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]

theorem hessian_push_sum (J : E → E) (h : ∀ i, Test (w i)) (u v x : E) :
    hessian J (∑ i, push (w i)) u v x = ∑ i, hessian J (push (w i)) u v x :=
  hessian_sum _ (fun i => differentiable (h i)) (fun i => dir_differentiable (h i)) u v x

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
