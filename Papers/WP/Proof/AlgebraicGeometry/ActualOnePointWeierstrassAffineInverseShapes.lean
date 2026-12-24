import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineUnitWeights

/-! Inverse low-pole descriptions make the leading coefficients units in the
original affine short Weierstrass algebra. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type*} [CommRing R]

private theorem zChartAlgebra_normalForm_coefficients [Nontrivial R] (A B : R)
    {P Q P' Q' : R[X]}
    (h : algebraMap R[X] (zChartAlgebra A B) P +
        algebraMap R[X] (zChartAlgebra A B) Q * zChartAlgebraY A B =
      algebraMap R[X] (zChartAlgebra A B) P' +
        algebraMap R[X] (zChartAlgebra A B) Q' * zChartAlgebraY A B) :
    P = P' ∧ Q = Q' := by
  let basis := zChartAlgebra_basis A B
  have hPow (i : Fin 2) : basis i = zChartAlgebraY A B ^ (i : ℕ) := by
    change zChartAlgebra_basis A B i = _
    rw [zChartAlgebra_basis, Module.Basis.reindex_apply]
    exact (AdjoinRoot.powerBasis' (zChartPolynomial_monic A B)).basis_eq_pow _
  have h₀ : basis (0 : Fin 2) = 1 := by simpa using hPow 0
  have h₁ : basis (1 : Fin 2) = zChartAlgebraY A B := by simpa using hPow 1
  have hBasis : P • basis 0 + Q • basis 1 = P' • basis 0 + Q' • basis 1 := by
    simpa only [h₀, h₁, Algebra.smul_def, mul_one] using h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · have hp := congrArg (fun z => basis.repr z (0 : Fin 2)) hBasis
    simpa [map_add, map_smul, Finsupp.smul_apply, smul_eq_mul, h01.symm] using hp
  · have hq := congrArg (fun z => basis.repr z (1 : Fin 2)) hBasis
    simpa [map_add, map_smul, Finsupp.smul_apply, smul_eq_mul, h01] using hq

/-- Compare both actual coordinates after composing a pullback and its inverse.
The leading coefficients of the inverse are explicit inverses for those of
the forward pullback, even over a coefficient ring with zero divisors. -/
theorem zChartAlgebra_inverse_shapes_leadingUnits {A B A' B' : R}
    (e : zChartAlgebra A' B' ≃ₐ[R] zChartAlgebra A B)
    {a b c s d a' b' c' s' d' : R}
    (hx : e (zChartAlgebraX A' B') = algebraMap R (zChartAlgebra A B) c +
      algebraMap R (zChartAlgebra A B) s * zChartAlgebraX A B)
    (hy : e (zChartAlgebraY A' B') = algebraMap R (zChartAlgebra A B) a +
      algebraMap R (zChartAlgebra A B) b * zChartAlgebraX A B +
      algebraMap R (zChartAlgebra A B) d * zChartAlgebraY A B)
    (hx' : e.symm (zChartAlgebraX A B) = algebraMap R (zChartAlgebra A' B') c' +
      algebraMap R (zChartAlgebra A' B') s' * zChartAlgebraX A' B')
    (hy' : e.symm (zChartAlgebraY A B) = algebraMap R (zChartAlgebra A' B') a' +
      algebraMap R (zChartAlgebra A' B') b' * zChartAlgebraX A' B' +
      algebraMap R (zChartAlgebra A' B') d' * zChartAlgebraY A' B') :
    s' * s = 1 ∧ d' * d = 1 ∧ IsUnit s ∧ IsUnit d := by
  suffices h : s' * s = 1 ∧ d' * d = 1 from
    ⟨h.1, h.2, isUnit_iff_exists_inv'.mpr ⟨s', h.1⟩,
      isUnit_iff_exists_inv'.mpr ⟨d', h.2⟩⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · let : Subsingleton R := hR
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let : Nontrivial R := hR
  let x := zChartAlgebraX A B
  let y := zChartAlgebraY A B
  let M := algebraMap R[X] (zChartAlgebra A B)
  let C₀ := algebraMap R (zChartAlgebra A B)
  have hC (r : R) : M (C r) = C₀ r := rfl
  have hMX : M X = x := rfl
  have hRoundX : x = C₀ c' + C₀ s' * (C₀ c + C₀ s * x) := by
    simpa only [x, C₀, AlgEquiv.apply_symm_apply, map_add, map_mul, e.commutes, hx] using
      congrArg e hx'
  have hRoundY : y = C₀ a' + C₀ b' * (C₀ c + C₀ s * x) +
      C₀ d' * (C₀ a + C₀ b * x + C₀ d * y) := by
    simpa only [x, y, C₀, AlgEquiv.apply_symm_apply, map_add, map_mul, e.commutes, hx, hy] using
      congrArg e hy'
  have hFormX : M X + M 0 * y = M (C (c' + s' * c) + C (s' * s) * X) + M 0 * y := by
    calc
      _ = x := by simp only [hMX, map_zero, zero_mul, add_zero]
      _ = C₀ c' + C₀ s' * (C₀ c + C₀ s * x) := hRoundX
      _ = _ := by
        simp only [map_add, map_mul, map_zero, zero_mul, add_zero, hC, hMX]
        ring
  have hFormY : M 0 + M 1 * y =
      M (C (a' + b' * c + d' * a) + C (b' * s + d' * b) * X) + M (C (d' * d)) * y := by
    calc
      _ = y := by simp only [map_zero, map_one, zero_add, one_mul]
      _ = C₀ a' + C₀ b' * (C₀ c + C₀ s * x) +
          C₀ d' * (C₀ a + C₀ b * x + C₀ d * y) := hRoundY
      _ = _ := by
        simp only [map_add, map_mul, hC, hMX]
        ring
  have hPolyX := (zChartAlgebra_normalForm_coefficients A B hFormX).1
  have hPolyY := (zChartAlgebra_normalForm_coefficients A B hFormY).2
  constructor
  · simpa [coeff_C, coeff_C_mul_X] using
      (congrArg (fun p : R[X] => p.coeff 1) hPolyX).symm
  · simpa [coeff_C] using (congrArg (fun p : R[X] => p.coeff 0) hPolyY).symm

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
