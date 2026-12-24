import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizationIntersection

/-! A primitive denominator for nonintegral polynomial coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial IsLocalRing
open scoped nonZeroDivisors

variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K]

attribute [local instance] Polynomial.algebra


theorem primitive_polynomial_denominator (p : K[X])
    (h : p ∉ Set.range (algebraMap V[X] K[X])) :
    ∃ (d : V) (q : V[X]), d ∈ maximalIdeal V ∧ (∃ j, q.coeff j = 1) ∧
      algebraMap V[X] K[X] q = algebraMap V[X] K[X] (C d) * p := by
  classical
  let n := p.natDegree + 1
  have h' : ¬ ∀ i : Fin n, ∃ a : V, algebraMap V K a = p.coeff i := by
    intro he
    apply h
    change ∃ q : V[X], q.map (algebraMap V K) = p
    apply (mem_lifts _).mp
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    by_cases hi : i < n
    · exact he ⟨i, hi⟩
    · exact ⟨0, by rw [map_zero,
        coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (le_of_not_gt hi))]⟩
  obtain ⟨d, hd, _, u, hu, j, hj⟩ :=
    actualValuationColumn_primitive_denominator (fun i : Fin n => p.coeff i) h'
  refine ⟨d, ofFn n u, hd, ⟨j, ?_⟩, ?_⟩
  · rw [ofFn_coeff_eq_val_of_lt u j.isLt, hj]
  change (ofFn n u).map (algebraMap V K) = (C d).map (algebraMap V K) * p
  ext i
  rw [coeff_map, Polynomial.map_C, coeff_C_mul]
  by_cases hi : i < n
  · rw [ofFn_coeff_eq_val_of_lt u hi]
    exact hu ⟨i, hi⟩
  · rw [ofFn_coeff_eq_zero_of_ge u (le_of_not_gt hi), map_zero,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (le_of_not_gt hi)), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
