import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreHessianClosed

/-! The square of a closed real (1,1)-form projects to the Hessian of the
moving symbol energy on a compactly supported product presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → E} {A : Two (E × ℂ)} {f g : E × ℂ → ℝ}

omit [NormedSpace ℝ E] in
theorem product_neg (hJ : ∀ u, J (J u) = -u) (w : E × ℂ) :
    product J (product J w) = -w := by
  exact Prod.ext (hJ w.1) (show Complex.I * (Complex.I * w.2) = -w.2 by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul])

def energy (J : E → E) (f g : E × ℂ → ℝ) (A : Two (E × ℂ)) :=
  combined f g A (A - hessian (product J) f)

def separated (J : E → E) (f g : E × ℂ → ℝ) (A : Two (E × ℂ)) : Prop :=
  ∀ p, (∀ u v, hessian (product J) f u v p = A u v p) ∨
    (∀ u v, hessian (product J) g u v p = A u v p)

theorem energy_derivative (hJ : ∀ u, J (J u) = -u) (h : Closed (product J) A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : separated J f g A) (u v s t p : E × ℂ) :
    differential (conjugate (product J) (energy J f g A)) u v s t p =
      twoTwo A A u v s t p := by
  apply square_density h (h.sub (hessian_closed (product_neg hJ) hf)) hf hg
  · intro r w
    simp
  · rcases hd p with hp | hp
    · exact Or.inl fun r w => sub_eq_zero.mpr (hp r w).symm
    · exact Or.inr hp

theorem energy_smooth (hJ : ∀ u, J (J u) = -u) (h : Closed (product J) A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u v : E × ℂ) :
    ContDiff ℝ ∞ (energy J f g A u v) :=
  (hf.mul (h.smooth _ _)).add
    (hg.mul ((h.sub (hessian_closed (product_neg hJ) hf)).smooth _ _))

local notation "a" => ver E 1
local notation "b" => ver E Complex.I

theorem project (h₀ : J 0 = 0) (hJ : ∀ u, J (J u) = -u) (h : Closed (product J) A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : separated J f g A) (hc : ∀ u v, HasCompactSupport (energy J f g A u v))
    (u v x : E) :
    hessian J (push (energy J f g A a b)) u v x =
      ∫ z : ℂ, twoTwo A A (hor u) (hor v) a b (x, z) := by
  have ht (r s : E × ℂ) : Test (energy J f g A r s) :=
    ⟨energy_smooth hJ h hf hg _ _, hc r s⟩
  have he : energy J f g A (product J a) (product J b) = energy J f g A a b := by
    unfold energy combined
    rw [h.type, (h.sub (hessian_closed (product_neg hJ) hf)).type]
  rw [← push_hessian J h₀ ht he, push]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    energy_derivative hJ h hf hg hd _ _ _ _ (x, z))

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
