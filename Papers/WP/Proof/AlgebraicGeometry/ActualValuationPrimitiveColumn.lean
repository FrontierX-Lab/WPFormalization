import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Primitive columns over valuation rings and primitive relations in local algebras. -/

noncomputable section
set_option autoImplicit false

open IsLocalRing Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves

section Columns

variable {K I : Type} [Field K]

/-- Normalize a nonzero finite list at a largest entry of the original valued field. -/
theorem actualValuationColumn_normalize [Finite I] (V : Type) [CommRing V] [IsDomain V]
    [ValuationRing V] [Algebra V K] [IsFractionRing V K] (c : I → K) (i : I) (hi : c i ≠ 0) :
    ∃ (j : I) (u : I → V), c j ≠ 0 ∧ u j = 1 ∧
      ∀ k, algebraMap V K (u k) * c j = c k := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => ValuationRing.valuation V K (c k)) ⟨i, Finset.mem_univ i⟩
  have h (k : I) : ∃ a : V, a • c j = c k := hj k (Finset.mem_univ k)
  choose u hu using h
  simp only [Algebra.smul_def] at hu
  have hn : c j ≠ 0 := by
    intro h0
    exact hi ((hu i).symm.trans (by rw [h0, mul_zero]))
  refine ⟨j, u, hn, ?_, hu⟩
  apply IsFractionRing.injective V K
  exact mul_right_cancel₀ hn ((hu j).trans (by rw [map_one, one_mul]))

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra V K]
    [IsFractionRing V K]

/-- If a column is not integral, a nonzero element of the maximal ideal clears its
denominators while leaving a unit coordinate. No discreteness is required. -/
theorem actualValuationColumn_primitive_denominator [Finite I] (c : I → K)
    (h : ¬ ∀ i, ∃ a : V, algebraMap V K a = c i) :
    ∃ d ∈ maximalIdeal V, d ≠ 0 ∧ ∃ u : I → V,
      (∀ i, algebraMap V K (u i) = algebraMap V K d * c i) ∧ ∃ i, u i = 1 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hn : c i ≠ 0 := fun e => hi ⟨0, (map_zero _).trans e.symm⟩
  obtain ⟨j, u, hj, hu, hm⟩ := actualValuationColumn_normalize V c i hn
  have hbad : ¬ IsLocalization.IsInteger V (c j) := by
    rintro ⟨a, ha⟩
    exact hi ⟨u i * a, by rw [map_mul, ha, hm]⟩
  obtain ⟨d, hd⟩ := (ValuationRing.isInteger_or_isInteger V (c j)).resolve_left hbad
  have h1 : algebraMap V K d * c j = 1 := by rw [hd, inv_mul_cancel₀ hj]
  have hmax : d ∈ maximalIdeal V := by
    by_contra he
    obtain ⟨b, hb⟩ := (notMem_maximalIdeal.mp he).exists_left_inv
    apply hbad
    refine ⟨b, ?_⟩
    calc
      _ = algebraMap V K b * (algebraMap V K d * c j) := by rw [h1, mul_one]
      _ = c j := by rw [← mul_assoc, ← map_mul, hb, map_one, one_mul]
  have hd0 : d ≠ 0 := by
    intro e
    rw [e, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨d, hmax, hd0, u, fun k => ?_, j, hu⟩
  rw [← hm k, mul_left_comm, h1, mul_one]

/-- A normalized pullback vanishing on the special fibre forces the entire column
to be integral whenever the reduced generators are linearly independent. -/
theorem actualValuationColumn_integral {k W : Type}
    [Fintype I] [Field k] [AddCommGroup W] [Module k W]
    (ρ : V →+* k) (u : I → W) (hu : LinearIndependent k u) (c : I → K)
    (hzero : ∀ d ∈ maximalIdeal V, d ≠ 0 → ∀ b : I → V,
      (∀ i, algebraMap V K (b i) = algebraMap V K d * c i) → ∑ i, ρ (b i) • u i = 0) :
    ∃ b : I → V, ∀ i, algebraMap V K (b i) = c i := by
  by_cases h : ∀ i, ∃ a : V, algebraMap V K a = c i
  · choose b hb using h
    exact ⟨b, hb⟩
  obtain ⟨d, hd, hd0, b, hb, j, hj⟩ := actualValuationColumn_primitive_denominator c h
  have he := Fintype.linearIndependent_iff.mp hu (fun i => ρ (b i))
    (hzero d hd hd0 b hb) j
  rw [hj, map_one] at he
  exact (one_ne_zero he).elim

end Columns

section LocalRelation

variable {A L : Type} [CommRing A] [IsLocalRing A] [CommRing L] [Algebra A L]
    [IsIntegrallyClosedIn A L]

/-- A primitive relation over a relatively integrally closed local ring forces
either the root or its reciprocal to come from the ring. -/
theorem actualLocalPrimitiveRelation_integer_or_inverse
    (x : L) (f : A[X]) (hf : aeval x f = 0) (i : ℕ) (hi : IsUnit (f.coeff i)) :
    (∃ b : A, algebraMap A L b = x) ∨ ∃ b : A, algebraMap A L b * x = 1 := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f i with
  | h n ih =>
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
      (isIntegral_leadingCoeff_smul f x hf)
    have ham : algebraMap A L a = algebraMap A L f.leadingCoeff * x := by
      simpa only [Algebra.smul_def] using ha
    by_cases hu : IsUnit f.leadingCoeff
    · obtain ⟨b, hb⟩ := hu.exists_left_inv
      exact Or.inl ⟨b * a, by rw [map_mul, ham, ← mul_assoc, ← map_mul, hb, map_one, one_mul]⟩
    by_cases hv : IsUnit a
    · obtain ⟨b, hb⟩ := hv.exists_left_inv
      exact Or.inr ⟨b * f.leadingCoeff,
        by rw [map_mul, mul_assoc, ← ham, ← map_mul, hb, map_one]⟩
    have hne : i ≠ f.natDegree := by
      rintro rfl
      exact hu hi
    have hlt := lt_of_le_of_ne (le_natDegree_of_ne_zero hi.ne_zero) hne
    obtain _ | m := n
    · omega
    refine ih _ ?_ (f.eraseLead + C a * X ^ m) (hn := rfl) ?_ i ?_
    · exact Nat.lt_succ_of_le (natDegree_add_le_of_degree_le
        ((eraseLead_natDegree_le f).trans (by omega))
        ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le m)))
    · simp [← self_sub_monomial_natDegree_leadingCoeff, hf, hn, pow_succ',
        ← Algebra.smul_def, ← Algebra.smul_mul_assoc, ← ha]
    · rw [coeff_add, eraseLead_coeff_of_ne (f := f) i hne, coeff_C_mul_X_pow]
      have hmem : (if i = m then a else 0) ∈ maximalIdeal A := by
        split
        · exact hv
        · exact (maximalIdeal A).zero_mem
      exact notMem_maximalIdeal.mp (fun h => notMem_maximalIdeal.mpr hi
        (((maximalIdeal A).add_mem_iff_left hmem).mp h))

end LocalRelation

/-- The original field is the fraction field of the local ring under the primitive
relation criterion. In particular the local ring is a valuation ring. -/
theorem actualLocalPrimitiveRelations_valuation
    (A L : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Field L] [Algebra A L]
    [IsIntegrallyClosedIn A L]
    (h : ∀ x : L, ∃ f : A[X], aeval x f = 0 ∧ ∃ i, IsUnit (f.coeff i)) :
    IsFractionRing A L ∧ ValuationRing A := by
  have hc (x : L) : ∃ a : A, x = algebraMap A L a ∨ x⁻¹ = algebraMap A L a := by
    obtain ⟨p, hp, i, hi⟩ := h x
    rcases actualLocalPrimitiveRelation_integer_or_inverse x p hp i hi with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, Or.inl ha.symm⟩
    · exact ⟨a, Or.inr (eq_inv_of_mul_eq_one_left ha).symm⟩
  let hfrac : IsFractionRing A L :=
    isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective hc
      (isIntegrallyClosedIn_iff.mp (inferInstanceAs (IsIntegrallyClosedIn A L))).1
  refine ⟨hfrac, (ValuationRing.iff_isInteger_or_isInteger A L).mpr ?_⟩
  intro x
  obtain ⟨a, ha | ha⟩ := hc x
  · exact Or.inl ⟨a, ha.symm⟩
  · exact Or.inr ⟨a, ha.symm⟩

end WP.AlgebraicGeometry.MarkedCurves
