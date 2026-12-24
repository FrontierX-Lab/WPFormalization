import Papers.WP.Proof.AlgebraicGeometry.ActualGenusOneCubicCoordinateRing
import Mathlib.Tactic.NormNum

/-! The two actual coordinates undergo an invertible change to a short cubic. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

private def cubicFirstHalf (c : Fin 5 → K) : K := c 4 / 2
private def cubicSecondHalf (c : Fin 5 → K) : K := c 2 / 2
private def cubicSquareQuadratic (c : Fin 5 → K) : K := c 3 + cubicFirstHalf c ^ 2
private def cubicSquareLinear (c : Fin 5 → K) : K :=
  c 1 + 2 * cubicFirstHalf c * cubicSecondHalf c
private def cubicSquareConstant (c : Fin 5 → K) : K := c 0 + cubicSecondHalf c ^ 2

/-- The actual shift in the first coordinate after completing the square. -/
def actualGenusOneCubicShift (c : Fin 5 → K) : K := cubicSquareQuadratic c / 3

/-- Completing the square and shifting the first coordinate gives the short linear coefficient. -/
def actualGenusOneShortCubicA (c : Fin 5 → K) : K :=
  cubicSquareLinear c - 3 * actualGenusOneCubicShift c ^ 2

/-- Completing the square and shifting the first coordinate gives the short constant. -/
def actualGenusOneShortCubicB (c : Fin 5 → K) : K :=
  cubicSquareConstant c - cubicSquareLinear c * actualGenusOneCubicShift c +
    2 * actualGenusOneCubicShift c ^ 3

/-- The shifted first function on the original affine complement. -/
def actualGenusOneShortCoordinateX (c : Fin 5 → K) (x : B) : B :=
  x + algebraMap K B (actualGenusOneCubicShift c)

/-- The second function after subtracting its actual linear and constant terms. -/
def actualGenusOneShortCoordinateY (c : Fin 5 → K) (x y : B) : B :=
  y - algebraMap K B (cubicFirstHalf c) * x - algebraMap K B (cubicSecondHalf c)

set_option maxHeartbeats 650000 in
-- The two polynomial identities are checked in the literal affine coordinate ring.
/-- The short Weierstrass relation holds in the original section ring. -/
theorem actualGenusOneShortCoordinates_equation [CharZero K] (c : Fin 5 → K) (x y : B)
    (hc : ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → B) i = y ^ 2 - x ^ 3) :
    actualGenusOneShortCoordinateY c x y ^ 2 = actualGenusOneShortCoordinateX c x ^ 3 +
      algebraMap K B (actualGenusOneShortCubicA c) * actualGenusOneShortCoordinateX c x +
      algebraMap K B (actualGenusOneShortCubicB c) := by
  have h : algebraMap K B (c 0) + algebraMap K B (c 1) * x + algebraMap K B (c 2) * y +
      algebraMap K B (c 3) * x ^ 2 + algebraMap K B (c 4) * (x * y) = y ^ 2 - x ^ 3 := by
    simpa [Fin.sum_univ_succ, Algebra.smul_def, add_assoc] using hc
  have hTwo : (2 : K) ≠ 0 := by norm_num
  have hThree : (3 : K) ≠ 0 := by norm_num
  have hFirst : c 4 = 2 * cubicFirstHalf c := by
    rw [cubicFirstHalf, mul_comm (2 : K), div_mul_cancel₀ _ hTwo]
  have hSecond : c 2 = 2 * cubicSecondHalf c := by
    rw [cubicSecondHalf, mul_comm (2 : K), div_mul_cancel₀ _ hTwo]
  have hShift : cubicSquareQuadratic c = 3 * actualGenusOneCubicShift c := by
    rw [actualGenusOneCubicShift, mul_comm (3 : K), div_mul_cancel₀ _ hThree]
  have hSquare : actualGenusOneShortCoordinateY c x y ^ 2 =
      x ^ 3 + algebraMap K B (cubicSquareQuadratic c) * x ^ 2 +
        algebraMap K B (cubicSquareLinear c) * x + algebraMap K B (cubicSquareConstant c) := by
    rw [hFirst, hSecond] at h
    simp only [map_mul, map_ofNat] at h
    simp only [actualGenusOneShortCoordinateY, cubicSquareQuadratic, cubicSquareLinear,
      cubicSquareConstant, map_add, map_mul, map_pow, map_ofNat]
    linear_combination -h
  rw [hSquare, hShift]
  simp only [actualGenusOneShortCoordinateX, actualGenusOneShortCubicA, actualGenusOneShortCubicB,
    map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- The inverse change expresses the original coordinates in the short ones. -/
theorem actualGenusOneShortCoordinates_adjoin (c : Fin 5 → K) (x y : B)
    (hGen : Algebra.adjoin K ({x,y} : Set B) = ⊤) :
    Algebra.adjoin K
      ({actualGenusOneShortCoordinateX c x, actualGenusOneShortCoordinateY c x y} : Set B) =
      ⊤ := by
  let x' := actualGenusOneShortCoordinateX c x
  let y' := actualGenusOneShortCoordinateY c x y
  let S := Algebra.adjoin K ({x',y'} : Set B)
  have hx' : x' ∈ S := Algebra.subset_adjoin (by simp)
  have hy' : y' ∈ S := Algebra.subset_adjoin (by simp)
  have hx : x ∈ S := by
    simpa [x',actualGenusOneShortCoordinateX] using
      S.sub_mem hx' (S.algebraMap_mem (actualGenusOneCubicShift c))
  have hy : y ∈ S := by
    have h := S.add_mem (S.add_mem hy' (S.mul_mem (S.algebraMap_mem (cubicFirstHalf c)) hx))
      (S.algebraMap_mem (cubicSecondHalf c))
    change (y - algebraMap K B (cubicFirstHalf c) * x - algebraMap K B (cubicSecondHalf c)) +
        algebraMap K B (cubicFirstHalf c) * x + algebraMap K B (cubicSecondHalf c) ∈ S at h
    convert h using 1
    ring
  have hS : Algebra.adjoin K ({x,y} : Set B) ≤ S := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  rw [hGen] at hS
  exact top_unique hS

section PoleComparison

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra K A] [Algebra K C]

/-- The short change preserves the normalized pole equations over the literal local parameter. -/
theorem actualGenusOneShortCoordinates_numerators
    (r : A →ₐ[K] C) (s : B →ₐ[K] C) (c : Fin 5 → K) (t : A) (x y : B) (a b : A)
    (hx : ActualPoleNumerator r s t 2 x (1 + t * a))
    (hy : ActualPoleNumerator r s t 3 y (1 + t * b)) :
    ∃ a' b' : A,
      ActualPoleNumerator r s t 2 (actualGenusOneShortCoordinateX c x) (1 + t * a') ∧
      ActualPoleNumerator r s t 3 (actualGenusOneShortCoordinateY c x y) (1 + t * b') := by
  let a' := a + algebraMap K A (actualGenusOneCubicShift c) * t
  let b' :=
    b - algebraMap K A (cubicFirstHalf c) * (1 + t * a) - algebraMap K A (cubicSecondHalf c) * t ^ 2
  change r (1 + t * a) = r t ^ 2 * s x at hx
  change r (1 + t * b) = r t ^ 3 * s y at hy
  refine ⟨a',b',?_,?_⟩
  · change r (1 + t * a') = r t ^ 2 * s (actualGenusOneShortCoordinateX c x)
    have h := hx
    simp only [map_add, map_one, map_mul] at h
    simp only [a', actualGenusOneShortCoordinateX, map_add, map_one, map_mul, AlgHom.commutes]
    linear_combination h
  · change r (1 + t * b') = r t ^ 3 * s (actualGenusOneShortCoordinateY c x y)
    have hX := hx
    have hY := hy
    simp only [map_add, map_one, map_mul] at hX hY
    simp only [b', actualGenusOneShortCoordinateY, map_add, map_one, map_mul, map_sub, map_pow,
      AlgHom.commutes]
    linear_combination hY - (r t * algebraMap K C (cubicFirstHalf c)) * hX

/-- The literal short affine polynomial, monic in the second coordinate. -/
def actualGenusOneShortCubicPolynomial (a b : K) : Polynomial (Polynomial K) :=
  X ^ 2 - Polynomial.C (X ^ 3 + Polynomial.C a * X + Polynomial.C b)

private theorem actualGenusOneShortCubicPolynomial_monic (a b : K) :
    (actualGenusOneShortCubicPolynomial a b).Monic := monic_X_pow_sub_C _ (by decide)

private theorem actualGenusOneShortCubicPolynomial_natDegree (a b : K) :
    (actualGenusOneShortCubicPolynomial a b).natDegree = 2 := natDegree_X_pow_sub_C

/-- The normalized short relation generates the actual coordinate ideal. -/
def actualGenusOneShortCoordinateRingEquiv [CharZero K]
    (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K) (t : A)
    (hInjective : Function.Injective r) (ht : ε t = 0)
    (c : Fin 5 → K) (x y : B) (a b : A)
    (hx : ActualPoleNumerator r s t 2 x (1 + t * a))
    (hy : ActualPoleNumerator r s t 3 y (1 + t * b))
    (hc : ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → B) i = y ^ 2 - x ^ 3)
    (hGen : Algebra.adjoin K ({x,y} : Set B) = ⊤) :
    (Polynomial (Polynomial K) ⧸ Ideal.span
      {actualGenusOneShortCubicPolynomial (actualGenusOneShortCubicA c)
        (actualGenusOneShortCubicB c)})
      ≃ₐ[K] B := by
  let x' := actualGenusOneShortCoordinateX c x
  let y' := actualGenusOneShortCoordinateY c x y
  let A₀ := actualGenusOneShortCubicA c
  let B₀ := actualGenusOneShortCubicB c
  let P := actualGenusOneShortCubicPolynomial A₀ B₀
  have hIndependent : LinearIndependent K
      (Sum.elim (fun a : ℕ => x' ^ a) (fun a : ℕ => x' ^ a * y')) := by
    obtain ⟨a',b',hx',hy'⟩ := actualGenusOneShortCoordinates_numerators r s c t x y a b hx hy
    exact actualPoleMonomials_linearIndependent r s ε t hInjective ht x' y'
      (1 + t * a') (1 + t * b') hx' hy' (by simp [ht]) (by simp [ht])
  have hRelation : actualGenusOneCubicEvaluation x' y' P = 0 := by
    simp only [P, actualGenusOneShortCubicPolynomial, map_sub, map_pow, map_add, map_mul,
      actualGenusOneCubicEvaluation_first, actualGenusOneCubicEvaluation_second, aeval_X, aeval_C]
    exact sub_eq_zero.mpr (actualGenusOneShortCoordinates_equation c x y hc)
  exact actualGenusOneCubicCoordinateRingEquivOfRelation x' y' P
    (actualGenusOneShortCubicPolynomial_monic A₀ B₀)
    (actualGenusOneShortCubicPolynomial_natDegree A₀ B₀)
    hRelation hIndependent
    (actualGenusOneShortCoordinates_adjoin c x y hGen)

@[simp]
theorem actualGenusOneShortCoordinateRingEquiv_mk [CharZero K]
    (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K) (t : A)
    (hInjective : Function.Injective r) (ht : ε t = 0)
    (c : Fin 5 → K) (x y : B) (a b : A)
    (hx : ActualPoleNumerator r s t 2 x (1 + t * a))
    (hy : ActualPoleNumerator r s t 3 y (1 + t * b))
    (hc : ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → B) i = y ^ 2 - x ^ 3)
    (hGen : Algebra.adjoin K ({x,y} : Set B) = ⊤) (g : Polynomial (Polynomial K)) :
    actualGenusOneShortCoordinateRingEquiv r s ε t hInjective ht c x y a b hx hy hc hGen
      (Ideal.Quotient.mk _ g) = actualGenusOneCubicEvaluation
        (actualGenusOneShortCoordinateX c x) (actualGenusOneShortCoordinateY c x y) g := by
  unfold actualGenusOneShortCoordinateRingEquiv
  rfl

end PoleComparison

end WP.AlgebraicGeometry.MarkedCurves
