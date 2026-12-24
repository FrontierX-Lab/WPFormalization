import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartAlgebras
import Mathlib.Tactic.Ring

/-! Short Weierstrass coefficient comparison with units over a commutative ring.
The algebra map pulls the target chart back to the source chart. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type*} [CommRing R]

/-- The first affine coordinate of the original monic chart over the base ring. -/
abbrev zChartAlgebraX (A B : R) : zChartAlgebra A B :=
  AdjoinRoot.of (zChartPolynomial A B) (Polynomial.X : R[X])

/-- The second affine coordinate of the original monic chart over the base ring. -/
abbrev zChartAlgebraY (A B : R) : zChartAlgebra A B :=
  AdjoinRoot.root (zChartPolynomial A B)

section Nontrivial

variable [Nontrivial R]

private theorem zChartUnit_basis_pow (A B : R) (i : Fin 2) :
    zChartAlgebra_basis A B i = zChartAlgebraY A B ^ (i : ℕ) := by
  rw [zChartAlgebra_basis, Module.Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' (zChartPolynomial_monic A B)).basis_eq_pow _

private theorem zChartUnit_coefficients_zero (A B : R) {P Q : R[X]}
    (h : algebraMap R[X] (zChartAlgebra A B) P +
        algebraMap R[X] (zChartAlgebra A B) Q * zChartAlgebraY A B = 0) :
    P = 0 ∧ Q = 0 := by
  let b := zChartAlgebra_basis A B
  have h0 : b (0 : Fin 2) = 1 := by simpa using zChartUnit_basis_pow A B 0
  have h1 : b (1 : Fin 2) = zChartAlgebraY A B := by
    simpa using zChartUnit_basis_pow A B 1
  have hBasis : P • b 0 + Q • b 1 = 0 := by
    simpa only [h0, h1, Algebra.smul_def, mul_one] using h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · have hP := congrArg (fun z => b.repr z (0 : Fin 2)) hBasis
    simpa [map_add, map_smul, Finsupp.smul_apply, smul_eq_mul, h01.symm] using hP
  · have hQ := congrArg (fun z => b.repr z (1 : Fin 2)) hBasis
    simpa [map_add, map_smul, Finsupp.smul_apply, smul_eq_mul, h01] using hQ

end Nontrivial

/-- Pullbacks between two actual charts are determined by the images of
the two affine coordinates in their domain. -/
theorem zChartAlgebra_equiv_ext {A B A' B' : R}
    {e f : zChartAlgebra A' B' ≃ₐ[R] zChartAlgebra A B}
    (hx : e (zChartAlgebraX A' B') = f (zChartAlgebraX A' B'))
    (hy : e (zChartAlgebraY A' B') = f (zChartAlgebraY A' B')) : e = f := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext'
  · exact Polynomial.algHom_ext hx
  · exact hy

/-- Apply the actual `A',B'` equation to the pullback and compare its
coefficients in the monic `A,B` chart algebra. -/
theorem zChartAlgebra_unit_coefficients (A B A' B' : R)
    (e : zChartAlgebra A' B' →ₐ[R] zChartAlgebra A B) {a b c s d : R}
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) (hs : IsUnit s) (hd : IsUnit d)
    (hx : e (zChartAlgebraX A' B') = algebraMap R (zChartAlgebra A B) c +
      algebraMap R (zChartAlgebra A B) s * zChartAlgebraX A B)
    (hy : e (zChartAlgebraY A' B') = algebraMap R (zChartAlgebra A B) a +
      algebraMap R (zChartAlgebra A B) b * zChartAlgebraX A B +
      algebraMap R (zChartAlgebra A B) d * zChartAlgebraY A B) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d ^ 2 = s ^ 3 ∧ A' = s ^ 2 * A ∧ B' = s ^ 3 * B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · let : Subsingleton R := hR
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let : Nontrivial R := hR
  let M := algebraMap R[X] (zChartAlgebra A B)
  let M' := algebraMap R[X] (zChartAlgebra A' B')
  let Y := zChartAlgebraY A B
  let Y' := zChartAlgebraY A' B'
  let G : R[X] := X ^ 3 + C A * X + C B
  let G' : R[X] := X ^ 3 + C A' * X + C B'
  let L : R[X] := C c + C s * X
  let P : R[X] := C a + C b * X
  have hC (k : R) : M (C k) = algebraMap R (zChartAlgebra A B) k := rfl
  have hC' (k : R) : M' (C k) = algebraMap R (zChartAlgebra A' B') k := rfl
  have hX : M X = zChartAlgebraX A B := rfl
  have hX' : M' X = zChartAlgebraX A' B' := rfl
  have hx' : e (M' X) = M L := by
    change e (M' X) = M (C c + C s * X)
    rw [hX', map_add, map_mul, hC, hC, hX]
    exact hx
  have hy' : e Y' = M P + M (C d) * Y := by
    change e (zChartAlgebraY A' B') = M (C a + C b * X) + M (C d) * zChartAlgebraY A B
    rw [map_add, map_mul, hC, hC, hC, hX]
    exact hy
  have hRel : Y ^ 2 = M G := zChartPolynomial_relation A B
  have hRel' : Y' ^ 2 = M' G' := zChartPolynomial_relation A' B'
  have hMoved : (M P + M (C d) * Y) ^ 2 = M (L ^ 3 + C A' * L + C B') := by
    have h := congrArg e hRel'
    simpa only [G', map_add, map_mul, map_pow, hC, hC', e.commutes, hx', hy'] using h
  let P₀ : R[X] := P ^ 2 + (C d) ^ 2 * G - (L ^ 3 + C A' * L + C B')
  let P₁ : R[X] := C (2 : R) * C d * P
  have hSplit : M P₀ + M P₁ * Y = 0 := by
    calc
      _ = (M P + M (C d) * Y) ^ 2 - M (L ^ 3 + C A' * L + C B') := by
        simp only [P₀, P₁, map_add, map_sub, map_mul, map_pow]
        rw [← hRel]
        simp only [hC, map_ofNat]
        ring
      _ = 0 := sub_eq_zero.mpr hMoved
  obtain ⟨hP₀, hP₁⟩ := zChartUnit_coefficients_zero A B hSplit
  have hP : P = 0 := by
    have hd₂ : IsUnit (C (2 : R) * C d) := (h₂.map C).mul (hd.map C)
    exact hd₂.mul_left_cancel (hP₁.trans (mul_zero _).symm)
  have ha : a = 0 := by
    simpa [P, coeff_C, coeff_C_mul_X] using congrArg (fun p : R[X] => p.coeff 0) hP
  have hb : b = 0 := by
    simpa [P, coeff_C, coeff_C_mul_X] using congrArg (fun p : R[X] => p.coeff 1) hP
  have hPoly : (C d) ^ 2 * G = L ^ 3 + C A' * L + C B' := by
    apply sub_eq_zero.mp
    simpa [P₀, hP] using hP₀
  have hExpanded : C (d ^ 2) * X ^ 3 + C (d ^ 2 * A) * X + C (d ^ 2 * B) =
      C (s ^ 3) * X ^ 3 + C (3 * c * s ^ 2) * X ^ 2 +
        C (3 * c ^ 2 * s + A' * s) * X + C (c ^ 3 + A' * c + B') := by
    calc
      _ = (C d) ^ 2 * G := by
        simp only [G, map_mul, map_pow]
        ring
      _ = _ := hPoly
      _ = _ := by
        simp only [L, map_add, map_mul, map_pow, map_ofNat]
        ring
  have hCube : d ^ 2 = s ^ 3 := by
    have h := congrArg (fun p : R[X] => p.coeff 3) hExpanded
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h
    norm_num at h
    exact h
  have hQuadratic : (3 : R) * c * s ^ 2 = 0 := by
    have h := congrArg (fun p : R[X] => p.coeff 2) hExpanded
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h
    norm_num at h
    exact h.symm
  have hc : c = 0 := by
    have h₃c : (3 : R) * c = 0 :=
      (hs.pow 2).mul_right_cancel (hQuadratic.trans (zero_mul _).symm)
    exact h₃.mul_left_cancel (h₃c.trans (mul_zero _).symm)
  have hLinear : d ^ 2 * A = A' * s := by
    have h := congrArg (fun p : R[X] => p.coeff 1) hExpanded
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h
    norm_num [hc] at h
    exact h
  have hConstant : d ^ 2 * B = B' := by
    have h := congrArg (fun p : R[X] => p.coeff 0) hExpanded
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h
    norm_num [hc] at h
    exact h
  have hA : s ^ 2 * A = A' := by
    apply hs.mul_right_cancel
    calc
      (s ^ 2 * A) * s = d ^ 2 * A := by rw [hCube]; ring
      _ = A' * s := hLinear
  have hB : s ^ 3 * B = B' := by simpa only [hCube] using hConstant
  exact ⟨ha, hb, hc, hCube, hA.symm, hB.symm⟩

/-- The two original coefficient pairs differ by the weights of the
actual coordinate pullback. -/
theorem zChartAlgebra_unit_weight (A B A' B' : R)
    (e : zChartAlgebra A' B' →ₐ[R] zChartAlgebra A B) {a b c s d : R}
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) (hs : IsUnit s) (hd : IsUnit d)
    (hx : e (zChartAlgebraX A' B') = algebraMap R (zChartAlgebra A B) c +
      algebraMap R (zChartAlgebra A B) s * zChartAlgebraX A B)
    (hy : e (zChartAlgebraY A' B') = algebraMap R (zChartAlgebra A B) a +
      algebraMap R (zChartAlgebra A B) b * zChartAlgebraX A B +
      algebraMap R (zChartAlgebra A B) d * zChartAlgebraY A B) :
    ∃ u : Rˣ, (u : R) * s = d ∧ A' = (u : R) ^ 4 * A ∧ B' = (u : R) ^ 6 * B ∧
      e (zChartAlgebraX A' B') = algebraMap R (zChartAlgebra A B) ((u : R) ^ 2) *
        zChartAlgebraX A B ∧
      e (zChartAlgebraY A' B') = algebraMap R (zChartAlgebra A B) ((u : R) ^ 3) *
        zChartAlgebraY A B := by
  obtain ⟨ha, hb, hc, hCube, hA, hB⟩ :=
    zChartAlgebra_unit_coefficients A B A' B' e h₂ h₃ hs hd hx hy
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨d, rfl⟩ := hd
  let u := d * s⁻¹
  have hu : (u : R) * (s : R) = (d : R) := by
    change (d : R) * (↑s⁻¹ : R) * (s : R) = (d : R)
    rw [mul_assoc, s.inv_mul, mul_one]
  have hu₂ : (u : R) ^ 2 = (s : R) := by
    change ((d : R) * (↑s⁻¹ : R)) ^ 2 = (s : R)
    rw [mul_pow, hCube]
    calc
      _ = (s : R) * ((s : R) * (↑s⁻¹ : R)) ^ 2 := by ring
      _ = _ := by rw [s.mul_inv, one_pow, mul_one]
  have hu₃ : (u : R) ^ 3 = (d : R) := by
    rw [pow_succ, hu₂]
    change (s : R) * ((d : R) * (↑s⁻¹ : R)) = (d : R)
    rw [mul_left_comm, s.mul_inv, mul_one]
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · calc
      A' = s ^ 2 * A := hA
      _ = ((u : R) ^ 2) ^ 2 * A := by rw [hu₂]
      _ = (u : R) ^ 4 * A := by ring
  · calc
      B' = s ^ 3 * B := hB
      _ = ((u : R) ^ 2) ^ 3 * B := by rw [hu₂]
      _ = (u : R) ^ 6 * B := by ring
  · simpa [hc, hu₂] using hx
  · simpa [ha, hb, hu₃] using hy

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
