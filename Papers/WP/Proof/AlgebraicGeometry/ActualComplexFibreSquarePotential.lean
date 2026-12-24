import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreClosedProduct

/-! The two regularized divisors of a moving symbol can be chosen disjoint.
Their product then drops out of the Hessian identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → E} {A B : Two E} {f g : E → ℝ}

def combined (f g : E → ℝ) (A B : Two E) : Two E :=
  fun u v => f * A u v + g * B u v

theorem dir_add (h : ContDiff ℝ ∞ f) (k : ContDiff ℝ ∞ g) (u : E) :
    dir u (f + g) = dir u f + dir u g := by
  funext x
  unfold dir
  rw [fderiv_add (h.differentiable (by simp) _) (k.differentiable (by simp) _)]
  rfl

theorem conjugate_add (J : E → E) (h : ∀ u v, ContDiff ℝ ∞ (A u v))
    (k : ∀ u v, ContDiff ℝ ∞ (B u v)) :
    conjugate J (A + B) = conjugate J A + conjugate J B := by
  funext u v w x
  simp only [conjugate, Pi.add_apply, dir_add (h _ _) (k _ _), Pi.sub_apply]
  ring

theorem conjugate_smooth (J : E → E) (h : ∀ u v, ContDiff ℝ ∞ (A u v)) (u v w : E) :
    ContDiff ℝ ∞ (conjugate J A u v w) :=
  contDiff_const.mul (((smooth_dir (h _ _) _).sub (smooth_dir (h _ _) _)).add
    (smooth_dir (h _ _) _))

theorem combined_derivative (h : Closed J A) (k : Closed J B)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u v a b x : E) :
    differential (conjugate J (combined f g A B)) u v a b x =
      twoTwo (hessian J f) A u v a b x + twoTwo (hessian J g) B u v a b x := by
  have hp (s t : E) : ContDiff ℝ ∞ (mult f A s t) := hf.mul (h.smooth s t)
  have hq (s t : E) : ContDiff ℝ ∞ (mult g B s t) := hg.mul (k.smooth s t)
  rw [← h.hessian_mult hf, ← k.hessian_mult hg,
    show combined f g A B = mult f A + mult g B from rfl, conjugate_add J hp hq]
  simp only [differential, Pi.add_apply, Pi.sub_apply,
    dir_add (conjugate_smooth J hp _ _ _) (conjugate_smooth J hq _ _ _)]
  ring

/-- The vertical correction B is supported away from the second divisor,
where the second logarithmic potential has Hessian A. -/
theorem square_density (h : Closed J A) (k : Closed J B)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (u v a b x : E)
    (hp : ∀ r s, hessian J f r s x = A r s x - B r s x)
    (hd : (∀ r s, B r s x = 0) ∨ (∀ r s, hessian J g r s x = A r s x)) :
    differential (conjugate J (combined f g A B)) u v a b x =
      twoTwo A A u v a b x := by
  rw [combined_derivative h k hf hg]
  rcases hd with hz | he
  · simp only [twoTwo, hp, hz]
    ring
  · simp only [twoTwo, hp, he]
    ring

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
