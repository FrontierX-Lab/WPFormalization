import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneEvaluationScale

/-! Normalize the evaluation at every moving point by the auxiliary rational
section itself. This also works for a divisor with no points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

section Field

variable {K : Type} [Field K] {G : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n}
    {C : Cut G a k} {D : Cut G b l} {H : Cut G 3 s} {I : Cut G 2 t}

theorem Apart.eval_ne (h : Apart C D) (i : Fin k) : C.eval i D.eqn ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp h.right.ne_zero) i (Finset.mem_univ _)

def normalization (h : Apart C H) (j : Apart C I) (i : Fin k) : Kˣ :=
  Units.mk0 (C.eval i I.eqn / C.eval i H.eqn) (div_ne_zero (j.eval_ne i) (h.eval_ne i))

theorem normalization_one (h : Apart C H) (j : Apart C I) (i : Fin k) :
    (C.rescale (normalization h j)).eval i H.eqn /
      (C.rescale (normalization h j)).eval i I.eqn = 1 := by
  rw [C.scaled _ i H.grade, C.scaled _ i I.grade]
  have he : (normalization h j i : K) * C.eval i H.eqn = C.eval i I.eqn :=
    div_mul_cancel₀ _ (h.eval_ne i)
  rw [pow_succ _ 2, mul_assoc, he]
  exact div_self (mul_ne_zero (pow_ne_zero _ (normalization h j i).ne_zero) (j.eval_ne i))

theorem Apart.flip (h : Apart C D) : Apart D C := ⟨h.right,h.left⟩

theorem apart_both (h : Apart C D) (u : Fin k → Kˣ) (v : Fin l → Kˣ) :
    Apart (C.rescale u) (D.rescale v) :=
  (D.apart_rescale v (C.apart_rescale u h).flip).flip

end Field

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
