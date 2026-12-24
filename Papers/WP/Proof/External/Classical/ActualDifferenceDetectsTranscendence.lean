import Papers.WP.Proof.External.Classical.ActualGenericHyperplaneProduct

/-! A nonzero coordinate difference in an integral square detects transcendence
in characteristic zero, by differentiation along the diagonal. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]


local notation "μ₀" => Algebra.TensorProduct.lmul' K (S := A)

/-- A divided difference restricts to the formal derivative on the diagonal. -/
theorem divided_difference (x : A) (p : K[X]) :
    ∃ q : A ⊗[K] A, difference K (aeval x p) = difference K x * q ∧
      μ₀ q = aeval x (derivative p) := by
  let f : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeLeft
  let g : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeRight
  change ∃ q, f (aeval x p) - g (aeval x p) = (f x - g x) * q ∧
    μ₀ q = aeval x (derivative p)
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨0, by simp, by simp⟩
  | MC p a _ _ ih =>
    obtain ⟨q, hq, hm⟩ := ih
    refine ⟨q, ?_, ?_⟩
    · rw [map_add, map_add, map_add, aeval_C, f.commutes, g.commutes,
        add_sub_add_right_eq_sub]
      exact hq
    · simpa using hm
  | MX p _ ih =>
    obtain ⟨q, hq, hm⟩ := ih
    refine ⟨q * f x + g (aeval x p), ?_, ?_⟩
    · rw [map_mul, aeval_X, map_mul, map_mul, sub_eq_iff_eq_add.mp hq]
      ring
    · rw [map_add, map_mul, hm]
      simp [f, g, derivative_mul]

/-- Differentiating any polynomial relation gives another relation. -/
theorem derivative_relation [IsDomain (A ⊗[K] A)] {x : A} (hx : difference K x ≠ 0)
    {p : K[X]} (hp : aeval x p = 0) : aeval x (derivative p) = 0 := by
  obtain ⟨q, hq, hm⟩ := divided_difference x p
  have h : difference K x * q = 0 := by
    rw [← hq, hp, difference]
    simp
  rw [← hm, (mul_eq_zero.mp h).resolve_left hx, map_zero]

theorem transcendental_of_difference [IsDomain (A ⊗[K] A)] [IsAddTorsionFree K]
    (hi : Function.Injective (algebraMap K A)) {x : A} (hx : difference K x ≠ 0) :
    Transcendental K x := by
  apply transcendental_iff.mpr
  intro p hp
  induction p using WellFounded.induction (measure (Polynomial.natDegree (R := K))).wf with
  | h p ih =>
    by_cases h : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h, aeval_C] at hp
      rw [eq_C_of_natDegree_eq_zero h, hi (hp.trans (map_zero _).symm), map_zero]
    · have hd := ih (derivative p) (natDegree_derivative_lt h) (derivative_relation hx hp)
      exact False.elim (h (derivative_eq_zero.mp hd))

end WP.NefFoundations.Hyperplane
