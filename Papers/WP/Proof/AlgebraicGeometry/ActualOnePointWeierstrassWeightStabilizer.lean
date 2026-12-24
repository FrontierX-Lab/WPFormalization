import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum

/-! The actual coefficient weights have finite stabilizers on the punctured coefficient plane. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {K : Type*} [Field K]

/-- Units fixing the original coefficients under their short Weierstrass weights. -/
def zChartWeightStabilizer (A B : K) : Set Kˣ :=
  {u | (u : K) ^ 4 * A = A ∧ (u : K) ^ 6 * B = B}

private theorem finite_units_pow_eq_one (n : ℕ) (hn : 0 < n) :
    Set.Finite {u : Kˣ | (u : K) ^ n = 1} := by
  let p : K[X] := X ^ n - C 1
  have hRoots : {x : K | p.IsRoot x}.Finite :=
    Polynomial.finite_setOfPred_isRoot (X_pow_sub_C_ne_zero hn 1)
  refine (Set.Finite.preimage (f := ((↑) : Kˣ → K)) Units.val_injective.injOn hRoots).subset ?_
  intro u hu
  change p.IsRoot (u : K)
  change (u : K) ^ n = 1 at hu
  simpa [p, Polynomial.IsRoot.def, eval_X_pow, sub_eq_zero] using hu

/-- On the punctured coefficient plane, the units allowed by the original
weights form a finite set. -/
theorem zChartWeightStabilizer_finite (A B : K) (hp : A ≠ 0 ∨ B ≠ 0) :
    (zChartWeightStabilizer A B).Finite := by
  rcases hp with hA | hB
  · refine (finite_units_pow_eq_one (K := K) 4 (by decide)).subset ?_
    intro u hu
    change (u : K) ^ 4 * A = A ∧ (u : K) ^ 6 * B = B at hu
    exact mul_right_cancel₀ hA (hu.1.trans (one_mul A).symm)
  · refine (finite_units_pow_eq_one (K := K) 6 (by decide)).subset ?_
    intro u hu
    change (u : K) ^ 4 * A = A ∧ (u : K) ^ 6 * B = B at hu
    exact mul_right_cancel₀ hB (hu.2.trans (one_mul B).symm)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
