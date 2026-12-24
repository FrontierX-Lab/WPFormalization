import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite Laurent generators bound the actual two-chart scalar shifts
that are needed to cover every Laurent coefficient. -/

noncomputable section
set_option autoImplicit false

open LaurentPolynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K M : Type} [CommRing K] [AddCommGroup M]
  [Module K M] [Module (LaurentPolynomial K) M] [IsScalarTower K (LaurentPolynomial K) M]

omit [IsScalarTower K (LaurentPolynomial K) M] in
private theorem stable_powers (P : Submodule K M) (t : LaurentPolynomial K)
    (stable : ∀ x ∈ P, t • x ∈ P) (n : ℕ) {x : M} (hx : x ∈ P) : t ^ n • x ∈ P := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact stable _ ih

/-- A true Laurent shift is linear over the original field of coefficients. -/
def actualLaurentModuleShift (d : ℤ) : M →ₗ[K] M where
  toFun x := (T d : LaurentPolynomial K) • x
  map_add' x y := smul_add _ _ _
  map_smul' a x := by
    change (T d : LaurentPolynomial K) • (a • x) = a • ((T d : LaurentPolynomial K) • x)
    rw [← algebraMap_smul (LaurentPolynomial K) a x,
      ← algebraMap_smul (LaurentPolynomial K) a ((T d : LaurentPolynomial K) • x),
      ← mul_smul, ← mul_smul, mul_comm]

set_option maxHeartbeats 950000 in
-- Choose denominators only for finitely many original module generators.
/-- Two polynomial lattices which exhaust a finite Laurent module after
localization span that module after all sufficiently positive shifts. -/
theorem exists_actualLaurentModulePositiveDifference
    [Module.Finite (LaurentPolynomial K) M] (P N : Submodule K M)
    (stableP : ∀ x ∈ P, (T 1 : LaurentPolynomial K) • x ∈ P)
    (stableN : ∀ x ∈ N, (T (-1) : LaurentPolynomial K) • x ∈ N)
    (exhaustP : ∀ x, ∃ n : ℕ, (T (n : ℤ) : LaurentPolynomial K) • x ∈ P)
    (exhaustN : ∀ x, ∃ n : ℕ, (T (-(n : ℤ)) : LaurentPolynomial K) • x ∈ N) :
    ∃ bound : ℕ, ∀ d ≥ bound, P ⊔ N.map (actualLaurentModuleShift (d : ℤ)) = ⊤ := by
  classical
  obtain ⟨S,hS⟩ := Module.Finite.fg_top (R := LaurentPolynomial K) (M := M)
  choose np hp using fun s : S => exhaustP (s : M)
  choose nn hn using fun s : S => exhaustN (s : M)
  let bound : ℕ := S.attach.sup fun s => np s + nn s
  refine ⟨bound,fun d hd => ?_⟩
  let Q := P ⊔ N.map (actualLaurentModuleShift (d : ℤ))
  have hPowP (n : ℕ) {x : M} (hx : x ∈ P) :
      (T (n : ℤ) : LaurentPolynomial K) • x ∈ P := by
    have h := stable_powers P (T 1) stableP n hx
    rwa [T_pow, mul_one] at h
  have hPowN (n : ℕ) {x : M} (hx : x ∈ N) :
      (T (-(n : ℤ)) : LaurentPolynomial K) • x ∈ N := by
    have h := stable_powers N (T (-1)) stableN n hx
    rwa [T_pow, mul_neg_one] at h
  have hPow (s : S) (k : ℤ) : (T k : LaurentPolynomial K) • (s : M) ∈ Q := by
    by_cases hk : (np s : ℤ) ≤ k
    · let n := (k - (np s : ℤ)).toNat
      have h : (n : ℤ) + (np s : ℤ) = k := by dsimp [n]; omega
      have hP : (T k : LaurentPolynomial K) • (s : M) ∈ P := by
        rw [← h, T_add, mul_smul]
        exact hPowP n (hp s)
      exact (show P ≤ Q from le_sup_left) hP
    · let n := ((d : ℤ) - k - (nn s : ℤ)).toNat
      have hBound : np s + nn s ≤ d :=
        (Finset.le_sup (f := fun s => np s + nn s) (Finset.mem_attach S s)).trans hd
      have h : -(n : ℤ) + -(nn s : ℤ) = k - (d : ℤ) := by dsimp [n]; omega
      let x := (T (k - (d : ℤ)) : LaurentPolynomial K) • (s : M)
      have hx : x ∈ N := by
        change (T (k - (d : ℤ)) : LaurentPolynomial K) • (s : M) ∈ N
        rw [← h, T_add, mul_smul]
        exact hPowN n (hn s)
      apply (show N.map (actualLaurentModuleShift (d : ℤ)) ≤ Q from le_sup_right)
      refine ⟨x,hx,?_⟩
      change (T (d : ℤ) : LaurentPolynomial K) •
        ((T (k - (d : ℤ)) : LaurentPolynomial K) • (s : M)) = _
      rw [← mul_smul, ← T_add]
      congr 2
      omega
  have hScalar (s : S) (r : LaurentPolynomial K) : r • (s : M) ∈ Q := by
    induction r using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      rw [add_smul]
      exact Q.add_mem ha hb
    | C_mul_T k a =>
      rw [mul_smul, C_eq_algebraMap, algebraMap_smul]
      exact Q.smul_mem a (hPow s k)
  apply eq_top_iff.mpr
  intro x _
  have hx : x ∈ Submodule.span (LaurentPolynomial K) (Set.range (fun s : S => (s : M))) := by
    rw [show Set.range (fun s : S => (s : M)) = (↑S : Set M) from Subtype.range_coe, hS]
    exact Submodule.mem_top
  obtain ⟨w,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  exact Q.sum_mem fun s _ => hScalar s _

end WP.AlgebraicGeometry.ProjectiveH1
