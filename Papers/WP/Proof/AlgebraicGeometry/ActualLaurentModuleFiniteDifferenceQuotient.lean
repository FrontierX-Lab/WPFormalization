import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentModulePositiveDifference
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! The twisted two-lattice difference has a finite native quotient in
every degree, before its eventual exact range. -/

noncomputable section
set_option autoImplicit false

open LaurentPolynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K M : Type} [CommRing K] [AddCommGroup M]
  [Module K M] [Module (LaurentPolynomial K) M] [IsScalarTower K (LaurentPolynomial K) M]

omit [IsScalarTower K (LaurentPolynomial K) M] in
private theorem stable_pow (P : Submodule K M) (t : LaurentPolynomial K)
    (h : ∀ x ∈ P, t • x ∈ P) (n : ℕ) {x : M} (hx : x ∈ P) : t ^ n • x ∈ P := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_smul]; exact h _ ih

set_option maxHeartbeats 950000 in
-- Bound the exponents left between the two polynomial lattices on finitely many generators.
/-- The quotient by the sum of the two actual Laurent lattices is finite
over the ground ring for every integer twist. -/
theorem actualLaurentModuleDifference_finiteQuotient
    [Module.Finite (LaurentPolynomial K) M] (P N : Submodule K M) (d : ℤ)
    (stableP : ∀ x ∈ P, (T 1 : LaurentPolynomial K) • x ∈ P)
    (stableN : ∀ x ∈ N, (T (-1) : LaurentPolynomial K) • x ∈ N)
    (exhaustP : ∀ x, ∃ n : ℕ, (T (n : ℤ) : LaurentPolynomial K) • x ∈ P)
    (exhaustN : ∀ x, ∃ n : ℕ, (T (-(n : ℤ)) : LaurentPolynomial K) • x ∈ N) :
    Module.Finite K (M ⧸ (P ⊔ N.map (actualLaurentModuleShift d))) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := LaurentPolynomial K) (M := M)
  choose np hp using fun s : S => exhaustP (s : M)
  choose nn hn using fun s : S => exhaustN (s : M)
  let l : ℤ := d - (S.attach.sup nn : ℕ)
  let u : ℤ := (S.attach.sup np : ℕ)
  let G := (S ×ˢ Finset.Icc l u).image (fun p => (T p.2 : LaurentPolynomial K) • p.1)
  let Q := P ⊔ N.map (actualLaurentModuleShift d)
  let R := Submodule.span K (↑G : Set M)
  let A := R ⊔ Q
  have hPow (s : S) (k : ℤ) : (T k : LaurentPolynomial K) • (s : M) ∈ A := by
    by_cases hl : k < l
    · have hs : nn s ≤ S.attach.sup nn := Finset.le_sup (Finset.mem_attach S s)
      let n := (d - k - (nn s : ℤ)).toNat
      have h : -(n : ℤ) + -(nn s : ℤ) = k - d := by dsimp [n, l] at *; omega
      have hx : (T (k - d) : LaurentPolynomial K) • (s : M) ∈ N := by
        rw [← h, T_add, mul_smul]
        have hN := stable_pow N (T (-1)) stableN n (hn s)
        rwa [T_pow, mul_neg_one] at hN
      apply (show Q ≤ A from le_sup_right)
      apply (show N.map (actualLaurentModuleShift d) ≤ Q from le_sup_right)
      refine ⟨_, hx, ?_⟩
      change (T d : LaurentPolynomial K) • ((T (k - d) : LaurentPolynomial K) • (s : M)) = _
      rw [← mul_smul, ← T_add]
      congr 2
      omega
    · by_cases hu : u < k
      · have hs : np s ≤ S.attach.sup np := Finset.le_sup (Finset.mem_attach S s)
        let n := (k - (np s : ℤ)).toNat
        have h : (n : ℤ) + (np s : ℤ) = k := by dsimp [n, u] at *; omega
        apply (show Q ≤ A from le_sup_right)
        apply (show P ≤ Q from le_sup_left)
        rw [← h, T_add, mul_smul]
        have hP := stable_pow P (T 1) stableP n (hp s)
        rwa [T_pow, mul_one] at hP
      · have hk : k ∈ Finset.Icc l u := Finset.mem_Icc.mpr ⟨le_of_not_gt hl, le_of_not_gt hu⟩
        apply (show R ≤ A from le_sup_left)
        exact Submodule.subset_span (Finset.mem_image.mpr
          ⟨(s.val, k), Finset.mem_product.mpr ⟨s.property, hk⟩, rfl⟩)
  have hScalar (s : S) (r : LaurentPolynomial K) : r • (s : M) ∈ A := by
    induction r using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      rw [add_smul]
      exact A.add_mem ha hb
    | C_mul_T k a =>
      rw [mul_smul, C_eq_algebraMap, algebraMap_smul]
      exact A.smul_mem a (hPow s k)
  have hA : A = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hx : x ∈ Submodule.span (LaurentPolynomial K) (Set.range (fun s : S => (s : M))) := by
      rw [show Set.range (fun s : S => (s : M)) = (↑S : Set M) from Subtype.range_coe, hS]
      exact Submodule.mem_top
    obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    exact A.sum_mem fun s _ => hScalar s _
  have hTop : R.map Q.mkQ = ⊤ := by
    rw [LinearMap.map_eq_top_iff Q.range_mkQ, Q.ker_mkQ]
    exact hA
  exact ⟨hTop ▸ (Submodule.fg_span G.finite_toSet).map Q.mkQ⟩

end WP.AlgebraicGeometry.ProjectiveH1
