import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeGenusOnePoleFiltration
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Distinct normalized pole orders yield linear independence in the actual punctured ring. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves.RelativeGenusOne

variable {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

set_option maxHeartbeats 650000 in
-- Finitely many pole numerators are put over the same literal parameter power.
/-- The largest normalized pole isolates the coefficient of any finite relation. -/
theorem actualPoleNumerator_linearIndependent_of_distinct {ι : Type*}
    (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K) (t : A)
    (hInjective : Function.Injective r) (ht : ε t = 0)
    (weight : ι → ℕ) (hWeight : Function.Injective weight) (f : ι → B) (u : ι → A)
    (hNumerator : ∀ i, ActualPoleNumerator r s t (weight i) (f i) (u i))
    (hLeading : ∀ i, ε (u i) = 1) : LinearIndependent K f := by
  classical
  rw [linearIndependent_iff']
  intro S c hRelation i hi
  by_contra hNonzero
  let T := S.filter fun k => c k ≠ 0
  have hT : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hNonzero⟩⟩
  obtain ⟨j,hj,hMax⟩ := Finset.exists_max_image T weight hT
  let z := ∑ k ∈ T, c k • (t ^ (weight j - weight k) * u k)
  have hRelationT : ∑ k ∈ T, c k • f k = 0 := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans hRelation
    intro k hk hkt
    have hZero : c k = 0 := by
      by_contra h
      exact hkt (Finset.mem_filter.mpr ⟨hk,h⟩)
    simp [hZero]
  have hTerm (k : ι) (hk : k ∈ T) :
      r (c k • (t ^ (weight j - weight k) * u k)) = r t ^ weight j * s (c k • f k) := by
    have hNum := hNumerator k
    change r (u k) = r t ^ weight k * s (f k) at hNum
    calc
      _ = c k • (r t ^ (weight j - weight k) * (r t ^ weight k * s (f k))) := by
        rw [map_smul, map_mul, map_pow, hNum]
      _ = c k • (r t ^ weight j * s (f k)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hMax k hk)]
      _ = _ := by rw [map_smul, mul_smul_comm]
  have hZero : z = 0 := by
    apply hInjective
    rw [map_zero]
    change r (∑ k ∈ T, c k • (t ^ (weight j - weight k) * u k)) = 0
    rw [map_sum]
    calc
      _ = ∑ k ∈ T, r t ^ weight j * s (c k • f k) := Finset.sum_congr rfl hTerm
      _ = _ := by rw [← Finset.mul_sum, ← map_sum, hRelationT, map_zero, mul_zero]
  have hValue : ε z = c j := by
    change ε (∑ k ∈ T, c k • (t ^ (weight j - weight k) * u k)) = c j
    rw [map_sum, Finset.sum_eq_single_of_mem j hj]
    · simp [hLeading]
    · intro k hk hNe
      have hLt : weight k < weight j := lt_of_le_of_ne (hMax k hk) (fun h => hNe (hWeight h))
      have hPos : weight j - weight k ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hLt
      rw [map_smul, map_mul, map_pow, ht, zero_pow hPos, zero_mul, smul_zero]
  have hNonzeroJ : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  exact hNonzeroJ (by rw [← hValue, hZero, map_zero])

/-- After reducing the primitive relation, the remaining powers of `x`
and powers of `x` times `y` have pairwise distinct normalized pole orders. -/
theorem actualPoleMonomials_linearIndependent
    (r : A →ₐ[K] C) (s : B →ₐ[K] C) (ε : A →ₐ[K] K) (t : A)
    (hInjective : Function.Injective r) (ht : ε t = 0)
    (x y : B) (u v : A) (hx : ActualPoleNumerator r s t 2 x u)
    (hy : ActualPoleNumerator r s t 3 y v) (hu : ε u = 1) (hv : ε v = 1) :
    LinearIndependent K (Sum.elim (fun a : ℕ => x ^ a) (fun a : ℕ => x ^ a * y)) := by
  let weight : ℕ ⊕ ℕ → ℕ := Sum.elim (fun a => 2 * a) (fun a => 2 * a + 3)
  let numerator : ℕ ⊕ ℕ → A := Sum.elim (fun a => u ^ a) (fun a => u ^ a * v)
  have hWeight : Function.Injective weight := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change 2 * i = 2 * j at h
        exact congrArg Sum.inl (show i = j by omega)
      | inr j => change 2 * i = 2 * j + 3 at h; omega
    | inr i =>
      cases j with
      | inl j => change 2 * i + 3 = 2 * j at h; omega
      | inr j =>
        change 2 * i + 3 = 2 * j + 3 at h
        exact congrArg Sum.inr (show i = j by omega)
  have hPow (a : ℕ) : r (u ^ a) = r t ^ (2 * a) * s (x ^ a) := by
    change r u = r t ^ 2 * s x at hx
    simp only [map_pow, hx, mul_pow, ← pow_mul]
  apply actualPoleNumerator_linearIndependent_of_distinct r s ε t hInjective ht
    weight hWeight (u := numerator)
  · intro i
    cases i with
    | inl a => exact hPow a
    | inr a =>
      change r (u ^ a * v) = r t ^ (2 * a + 3) * s (x ^ a * y)
      change r v = r t ^ 3 * s y at hy
      rw [map_mul, hPow, hy, pow_add, map_mul]
      ring
  · intro i
    cases i <;> simp [numerator,hu,hv]

end WP.AlgebraicGeometry.MarkedCurves.RelativeGenusOne
