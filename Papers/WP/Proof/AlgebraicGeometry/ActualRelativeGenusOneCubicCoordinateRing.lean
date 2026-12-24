import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeGenusOnePoleIndependence
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-! The primitive monic cubic generates the entire kernel of the two actual coordinates. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves.RelativeGenusOne

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- The affine cubic as a polynomial in the second coordinate over the first-coordinate ring. -/
def actualGenusOnePrimitiveCubicPolynomial (c : Fin 5 → K) : Polynomial (Polynomial K) :=
  X ^ 2 -
    (C (C (c 4) * X + C (c 2)) * X + C (X ^ 3 + C (c 3) * X ^ 2 + C (c 1) * X + C (c 0)))

/-- Evaluate at the two literal functions of the original marked complement. -/
def actualGenusOneCubicEvaluation (x y : B) : Polynomial (Polynomial K) →ₐ[K] B :=
  ((Polynomial.aeval (R := B) y).restrictScalars K).comp
    (Polynomial.mapAlgHom (Polynomial.aeval (R := K) x))

@[simp]
theorem actualGenusOneCubicEvaluation_first (x y : B) (a : Polynomial K) :
    actualGenusOneCubicEvaluation (K := K) x y (C a) = Polynomial.aeval x a := by
  simp [actualGenusOneCubicEvaluation]

@[simp]
theorem actualGenusOneCubicEvaluation_second (x y : B) :
    actualGenusOneCubicEvaluation (K := K) x y X = y := by
  simp [actualGenusOneCubicEvaluation]

section

variable [Nontrivial K]

private theorem actualCubic_rhs_natDegree_le_one (a b : Polynomial K) :
    (C a * X + C b).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_mul_le (p := C a) (q := X)).trans ?_) ?_ <;> simp

theorem actualGenusOnePrimitiveCubicPolynomial_monic (c : Fin 5 → K) :
    (actualGenusOnePrimitiveCubicPolynomial c).Monic := by
  unfold actualGenusOnePrimitiveCubicPolynomial
  apply monic_X_pow_sub
  have h := degree_le_of_natDegree_le (actualCubic_rhs_natDegree_le_one
    (C (c 4) * X + C (c 2)) (X ^ 3 + C (c 3) * X ^ 2 + C (c 1) * X + C (c 0)))
  exact h.trans_lt (by norm_num)

theorem actualGenusOnePrimitiveCubicPolynomial_natDegree (c : Fin 5 → K) :
    (actualGenusOnePrimitiveCubicPolynomial c).natDegree = 2 := by
  unfold actualGenusOnePrimitiveCubicPolynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact (actualCubic_rhs_natDegree_le_one _ _).trans_lt (by decide)

end

private theorem cubicEvaluation_relation (x y : B) (c : Fin 5 → K)
    (hc : ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → B) i = y ^ 2 - x ^ 3) :
    actualGenusOneCubicEvaluation x y (actualGenusOnePrimitiveCubicPolynomial c) = 0 := by
  have h : algebraMap K B (c 0) + algebraMap K B (c 1) * x + algebraMap K B (c 2) * y +
      algebraMap K B (c 3) * x ^ 2 + algebraMap K B (c 4) * (x * y) = y ^ 2 - x ^ 3 := by
    simpa [Fin.sum_univ_succ, Algebra.smul_def, add_assoc] using hc
  simp only [actualGenusOnePrimitiveCubicPolynomial, map_sub, map_pow, map_add, map_mul,
    actualGenusOneCubicEvaluation_first, actualGenusOneCubicEvaluation_second, aeval_X, aeval_C]
  linear_combination -h

private theorem polynomial_meaning_of_coefficients (x : B) (p : Polynomial K) :
    Finsupp.linearCombination K (fun n : ℕ => x ^ n) p.coeff = Polynomial.aeval x p := by
  change (∑ n ∈ p.support, p.coeff n • x ^ n) = Polynomial.aeval x p
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, Algebra.smul_def]

private theorem cubicRemainder_eq_zero (x y : B)
    (hIndependent : LinearIndependent K
      (Sum.elim (fun a : ℕ => x ^ a) (fun a : ℕ => x ^ a * y)))
    (a b : Polynomial K) (h : Polynomial.aeval x a * y + Polynomial.aeval x b = 0) :
    a = 0 ∧ b = 0 := by
  let f : ℕ ⊕ ℕ → B := Sum.elim (fun n => x ^ n) (fun n => x ^ n * y)
  let left : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  let right : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inr, Sum.inr_injective⟩
  let w := Finsupp.embDomain right a.coeff + Finsupp.embDomain left b.coeff
  have hRight : Finsupp.linearCombination K (f ∘ right) a.coeff = Polynomial.aeval x a * y := by
    rw [← polynomial_meaning_of_coefficients x a]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change a.coeff i • (x ^ i * y) = (a.coeff i • x ^ i) * y
    rw [smul_mul_assoc]
  have hw : Finsupp.linearCombination K f w = 0 := by
    dsimp only [w]
    rw [map_add, Finsupp.linearCombination_embDomain, Finsupp.linearCombination_embDomain, hRight]
    change Polynomial.aeval x a * y + Finsupp.linearCombination K (fun n : ℕ => x ^ n) b.coeff = 0
    rw [polynomial_meaning_of_coefficients]
    exact h
  have hZero : w = 0 := (linearIndependent_iff.mp hIndependent) w hw
  constructor
  · ext i
    have hi := congrArg (fun d : (ℕ ⊕ ℕ) →₀ K => d (right i)) hZero
    have hDisjoint : right i ∉ Set.range left := by
      rintro ⟨j,hj⟩
      change Sum.inl j = Sum.inr i at hj
      cases hj
    change (Finsupp.embDomain right a.coeff + Finsupp.embDomain left b.coeff) (right i) = 0 at hi
    simpa [Finsupp.embDomain_of_notMem_range _ _ _ hDisjoint] using hi
  · ext i
    have hi := congrArg (fun d : (ℕ ⊕ ℕ) →₀ K => d (left i)) hZero
    have hDisjoint : left i ∉ Set.range right := by
      rintro ⟨j,hj⟩
      change Sum.inr j = Sum.inl i at hj
      cases hj
    change (Finsupp.embDomain right a.coeff + Finsupp.embDomain left b.coeff) (left i) = 0 at hi
    simpa [Finsupp.embDomain_of_notMem_range _ _ _ hDisjoint] using hi

set_option maxHeartbeats 650000 in
-- The exact polynomial remainder is read in the original two independent groups of powers.
/-- A monic quadratic relation in the second coordinate generates the actual kernel. -/
theorem actualGenusOneCubicEvaluation_ker_of_monic (x y : B) (P : Polynomial (Polynomial K))
    (hMonic : P.Monic) (hDegree : P.natDegree = 2) (hP : actualGenusOneCubicEvaluation x y P = 0)
    (hIndependent : LinearIndependent K
      (Sum.elim (fun a : ℕ => x ^ a) (fun a : ℕ => x ^ a * y))) :
    RingHom.ker (actualGenusOneCubicEvaluation (K := K) x y).toRingHom = Ideal.span {P} := by
  let E := actualGenusOneCubicEvaluation (K := K) x y
  apply le_antisymm
  · intro g hg
    change E g = 0 at hg
    have hPne : P ≠ 1 := by
      intro h
      simp [h] at hDegree
    have hRemainder : E (g %ₘ P) = 0 := by
      rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, hg, hP, zero_mul, sub_zero]
    have hSmall : (g %ₘ P).natDegree ≤ 1 := by
      have h := natDegree_modByMonic_lt g hMonic hPne
      rw [hDegree] at h
      omega
    obtain ⟨a,b,hSplit⟩ := exists_eq_X_add_C_of_natDegree_le_one hSmall
    rw [hSplit, map_add, map_mul] at hRemainder
    have h := cubicRemainder_eq_zero x y hIndependent a b (by simpa [E] using hRemainder)
    apply Ideal.mem_span_singleton.mpr
    apply (modByMonic_eq_zero_iff_dvd hMonic).mp
    simp [hSplit,h.1,h.2]
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hP

/-- The quotient evaluation still evaluates the two actual polynomial coordinates. -/
def actualGenusOneCubicQuotientEvaluation (x y : B) (P : Polynomial (Polynomial K))
    (hP : actualGenusOneCubicEvaluation x y P = 0) :
    (Polynomial (Polynomial K) ⧸ Ideal.span {P}) →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ (actualGenusOneCubicEvaluation x y) fun _ ha =>
    ((Ideal.span_singleton_le_iff_mem _).mpr (show P ∈ RingHom.ker
      (actualGenusOneCubicEvaluation x y).toRingHom from hP)) ha

/-- Evaluation at the actual coordinates identifies the quotient by a monic quadratic relation. -/
def actualGenusOneCubicCoordinateRingEquivOfRelation (x y : B) (P : Polynomial (Polynomial K))
    (hMonic : P.Monic) (hDegree : P.natDegree = 2) (hP : actualGenusOneCubicEvaluation x y P = 0)
    (hIndependent : LinearIndependent K
      (Sum.elim (fun a : ℕ => x ^ a) (fun a : ℕ => x ^ a * y)))
    (hGenerators : Algebra.adjoin K ({x,y} : Set B) = ⊤) :
    (Polynomial (Polynomial K) ⧸ Ideal.span {P}) ≃ₐ[K] B := by
  let E := actualGenusOneCubicEvaluation (K := K) x y
  have hRange : Algebra.adjoin K ({x,y} : Set B) ≤ E.range := by
    apply Algebra.adjoin_le
    intro a ha
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨C X, by simp [E]⟩
    · exact ⟨X, by simp [E]⟩
  rw [hGenerators] at hRange
  have hSurj : Function.Surjective E := by
    intro b
    exact hRange (show b ∈ (⊤ : Subalgebra K B) from by simp)
  have hKer := actualGenusOneCubicEvaluation_ker_of_monic x y P hMonic hDegree hP hIndependent
  let L := actualGenusOneCubicQuotientEvaluation x y P hP
  refine AlgEquiv.ofBijective L ⟨?_,?_⟩
  · exact RingHom.lift_injective_of_ker_le_ideal _ _ hKer.le
  · exact Ideal.Quotient.lift_surjective_of_surjective _ _ hSurj

@[simp]
theorem actualGenusOneCubicCoordinateRingEquivOfRelation_mk
    (x y : B) (P : Polynomial (Polynomial K))
    (hMonic : P.Monic) (hDegree : P.natDegree = 2) (hP : actualGenusOneCubicEvaluation x y P = 0)
    (hIndependent : LinearIndependent K
      (Sum.elim (fun a : ℕ => x ^ a) (fun a : ℕ => x ^ a * y)))
    (hGenerators : Algebra.adjoin K ({x,y} : Set B) = ⊤) (p : Polynomial (Polynomial K)) :
    actualGenusOneCubicCoordinateRingEquivOfRelation x y P hMonic hDegree hP
      hIndependent hGenerators
      (Ideal.Quotient.mk _ p) = actualGenusOneCubicEvaluation x y p := rfl

/-- The quotient by the single primitive cubic relation is the original affine section ring. -/
def actualGenusOneCubicCoordinateRingEquiv [Nontrivial K] (x y : B) (c : Fin 5 → K)
    (hc : ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → B) i = y ^ 2 - x ^ 3)
    (hIndependent : LinearIndependent K
      (Sum.elim (fun a : ℕ => x ^ a) (fun a : ℕ => x ^ a * y)))
    (hGenerators : Algebra.adjoin K ({x,y} : Set B) = ⊤) :
    (Polynomial (Polynomial K) ⧸ Ideal.span {actualGenusOnePrimitiveCubicPolynomial c})
      ≃ₐ[K] B :=
  actualGenusOneCubicCoordinateRingEquivOfRelation x y _
    (actualGenusOnePrimitiveCubicPolynomial_monic c)
    (actualGenusOnePrimitiveCubicPolynomial_natDegree c)
    (cubicEvaluation_relation x y c hc) hIndependent hGenerators

end WP.AlgebraicGeometry.MarkedCurves.RelativeGenusOne
