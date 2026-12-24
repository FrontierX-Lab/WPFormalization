import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLaurentPoleCutoff
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineUnitWeights
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Bounded poles of the two original monic chart coordinates over a general base ring. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R M L : Type*} [CommRing R] [CommRing M] [CommRing L]
  [Algebra R M] [Algebra R L] {A B : R}

/-- The monic Z chart has the true three-term profile through the third pole.
The third-pole coefficient is zero wherever the second-power denominator suffices. -/
theorem zChartAlgebra_laurentShape_through_three
    [Nontrivial R] (j : M →ₐ[R] L) (hj : Function.Injective j) (ε : M →ₐ[R] R)
    (ρ : zChartAlgebra A B →ₐ[R] L) (t u v : M) (ht : ε t = 0)
    (hu : ε u = 1) (hv : ε v = 1)
    (hx : j t ^ 2 * ρ (zChartAlgebraX A B) = j u)
    (hy : j t ^ 3 * ρ (zChartAlgebraY A B) = j v)
    (n : ℕ) (hn : n ≤ 3) (f : zChartAlgebra A B)
    (hf : ∃ z : M, j z = j t ^ n * ρ f) :
    ∃ c s d : R, f = algebraMap R (zChartAlgebra A B) c +
      algebraMap R (zChartAlgebra A B) s * zChartAlgebraX A B +
      algebraMap R (zChartAlgebra A B) d * zChartAlgebraY A B ∧ (n < 3 → d = 0) := by
  classical
  let x := zChartAlgebraX A B
  let y := zChartAlgebraY A B
  let b := zChartAlgebra_basis A B
  let G := algebraMap R[X] (zChartAlgebra A B)
  have hb (i : Fin 2) : b i = y ^ (i : ℕ) := by
    change zChartAlgebra_basis A B i = _
    rw [zChartAlgebra_basis, Module.Basis.reindex_apply]
    exact (AdjoinRoot.powerBasis' (zChartPolynomial_monic A B)).basis_eq_pow _
  have h₀ : b 0 = 1 := by simpa using hb 0
  have h₁ : b 1 = y := by simpa using hb 1
  let p := b.repr f (0 : Fin 2)
  let q := b.repr f (1 : Fin 2)
  have hpq : G p + G q * y = f := by
    simpa only [p, q, Fin.sum_univ_two, h₀, h₁, Algebra.smul_def, mul_one] using b.sum_repr f
  let c := p.toFinsupp.coeff.sumElim q.toFinsupp.coeff
  let w : ℕ ⊕ ℕ → ℕ := Sum.elim (fun i => 2 * i) (fun i => 2 * i + 3)
  let S : ℕ ⊕ ℕ → L := Sum.elim (fun i => (ρ x) ^ i) (fun i => (ρ x) ^ i * ρ y)
  let T : ℕ ⊕ ℕ → M := Sum.elim (fun i => u ^ i) (fun i => u ^ i * v)
  have hW : Function.Injective w := by
    intro i k he
    rcases i with i | i <;> rcases k with k | k <;> simp only [w, Sum.elim_inl, Sum.elim_inr] at he
    · exact congrArg Sum.inl (by omega : i = k)
    · omega
    · omega
    · exact congrArg Sum.inr (by omega : i = k)
  have hScale (i : ℕ ⊕ ℕ) : j t ^ w i * S i = j (T i) := by
    cases i with
    | inl k =>
      change j t ^ (2 * k) * (ρ x) ^ k = j (u ^ k)
      rw [pow_mul, ← mul_pow, hx, map_pow]
    | inr k =>
      change j t ^ (2 * k + 3) * ((ρ x) ^ k * ρ y) = j (u ^ k * v)
      rw [pow_add, pow_mul, map_mul, map_pow, ← hx, ← hy, mul_pow]
      ring
  have hLead (i : ℕ ⊕ ℕ) : ε (T i) = 1 := by
    cases i <;> simp [T, hu, hv]
  have hExp (P : R[X]) :
      ρ (G P) = ∑ i ∈ P.support, algebraMap R L (P.coeff i) * (ρ x) ^ i := by
    have h := congrArg (fun W => ρ (G W)) P.as_sum_support_C_mul_X_pow
    simpa only [map_sum, map_mul, map_pow, show G X = x from rfl,
      show ∀ a : R, G (C a) = algebraMap R (zChartAlgebra A B) a from fun _ => rfl,
      ρ.commutes] using h
  have hTotal : ρ f = ∑ i ∈ c.support, algebraMap R L (c i) * S i := by
    rw [← hpq, map_add, map_mul, hExp, hExp, Finset.sum_mul]
    change _ = c.sum (fun i a => algebraMap R L a * S i)
    dsimp only [c]
    rw [Finsupp.sum_sumElim]
    simp only [Finsupp.sum, Polynomial.support_toFinsupp, Polynomial.toFinsupp_apply, S,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr, mul_assoc]
  have hCut (i : ℕ ⊕ ℕ) (hi : n < w i) : c i = 0 :=
    actualMarkedLaurent_coeff_zero_of_pole_le j hj ε t ht S T w hW hScale hLead c n
      (by simpa only [← hTotal] using hf) i hi
  have hP (i : ℕ) (hi : 1 < i) : p.coeff i = 0 := by
    have h := hCut (.inl i) (by change n < 2 * i; omega)
    simpa only [c, Finsupp.sumElim_inl, Polynomial.toFinsupp_apply] using h
  have hQ (i : ℕ) (hi : 0 < i) : q.coeff i = 0 := by
    have h := hCut (.inr i) (by change n < 2 * i + 3; omega)
    simpa only [c, Finsupp.sumElim_inr, Polynomial.toFinsupp_apply] using h
  have hp : p = C (p.coeff 0) + C (p.coeff 1) * X := by
    ext i
    rcases i with _ | _ | i
    · simp
    · simp
    · simp [hP]
  have hq : q = C (q.coeff 0) := by
    ext i
    cases i
    · simp
    · simp [hQ]
  refine ⟨p.coeff 0, p.coeff 1, q.coeff 0, ?_, ?_⟩
  · rw [← hpq]
    conv_lhs => rw [hp, hq]
    rw [map_add, map_mul]
    rfl
  · intro hd
    have h := hCut (.inr 0) hd
    simpa only [c, Finsupp.sumElim_inr, Polynomial.toFinsupp_apply] using h

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
