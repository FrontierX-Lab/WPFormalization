import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Evaluation at finitely many points with unit differences, over a commutative ring. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace WP.NefFoundations

/-- The Chinese remainder representative with degree below the product of the linear factors. -/
theorem existsUnique_eval_of_unit_differences {B ι : Type} [CommRing B] [Nontrivial B]
    [Fintype ι] (nodes values : ι → B)
    (hNodes : ∀ ⦃i j⦄, i ≠ j → IsUnit (nodes i - nodes j)) :
    ∃! p : B[X], p.degree < (∏ i, (X - C (nodes i))).degree ∧
      ∀ i, p.eval (nodes i) = values i := by
  classical
  let f : ι → B[X] := fun i => X - C (nodes i)
  let product : B[X] := ∏ i, f i
  have hMonic : product.Monic := monic_prod_of_monic _ f (fun i _ => monic_X_sub_C (nodes i))
  have hCoprime : ∀ ⦃i j⦄, i ≠ j → IsCoprime (f i) (f j) := fun {i j} h =>
    isCoprime_X_sub_C_of_isUnit_sub (hNodes h)
  let I : ι → Ideal B[X] := fun i => Ideal.span {f i}
  have hIdeals : ∀ ⦃i j⦄, i ≠ j → IsCoprime (I i) (I j) := by
    intro i j h
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hCoprime h)
  let residues : (i : ι) → B[X] ⧸ I i := fun i => Ideal.Quotient.mk (I i) (C (values i))
  obtain ⟨q, hResidues⟩ := Ideal.pi_quotient_surjective hIdeals residues
  have hQ (i : ι) : q.eval (nodes i) = values i := by
    have hDiv : f i ∣ q - C (values i) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hResidues i))
    exact sub_eq_zero.mp (by simpa only [IsRoot.def, eval_sub, eval_C] using
      (Polynomial.dvd_iff_isRoot.mp hDiv))
  have hProduct (i : ι) : product.eval (nodes i) = 0 := by
    change (∏ j, f j).eval (nodes i) = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f])
  refine ⟨q %ₘ product, ⟨degree_modByMonic_lt _ hMonic, ?_⟩, ?_⟩
  · intro i
    rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, hProduct, zero_mul, sub_zero, hQ]
  · intro p hp
    let r : B[X] := p - q %ₘ product
    have hr : product ∣ r := Fintype.prod_dvd_of_coprime hCoprime fun i => by
      apply Polynomial.dvd_iff_isRoot.mpr
      rw [IsRoot.def]
      change (p - q %ₘ product).eval (nodes i) = 0
      rw [eval_sub, hp.2 i, modByMonic_eq_sub_mul_div, eval_sub, eval_mul,
        hProduct, zero_mul, sub_zero, hQ, sub_self]
    have hDegree : r.degree < product.degree :=
      (degree_sub_le _ _).trans_lt (max_lt hp.1 (degree_modByMonic_lt _ hMonic))
    by_contra hne
    exact hMonic.not_dvd_of_degree_lt (sub_ne_zero.mpr hne) hDegree hr

end WP.NefFoundations
