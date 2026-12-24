import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineUnitWeights

/-! The two original weighted affine coordinates detect the unit over the base ring. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type*} [CommRing R]

/-- The original weighted x and y coordinates uniquely determine the unit,
including over a base with zero divisors. -/
theorem zChartAlgebra_weightedCoordinates_injective (A B : R) :
    Function.Injective (fun u : Rˣ =>
      (algebraMap R (zChartAlgebra A B) ((u : R) ^ 2) * zChartAlgebraX A B,
       algebraMap R (zChartAlgebra A B) ((u : R) ^ 3) * zChartAlgebraY A B)) := by
  intro u v h
  rcases subsingleton_or_nontrivial R with hR | hR
  · let : Subsingleton R := hR
    exact Units.ext (Subsingleton.elim _ _)
  let : Nontrivial R := hR
  let b := zChartAlgebra_basis A B
  let M := algebraMap R[X] (zChartAlgebra A B)
  have hBasis (i : Fin 2) : b i = zChartAlgebraY A B ^ (i : ℕ) := by
    change zChartAlgebra_basis A B i = _
    rw [zChartAlgebra_basis, Module.Basis.reindex_apply]
    exact (AdjoinRoot.powerBasis' (zChartPolynomial_monic A B)).basis_eq_pow _
  have hZero : b (0 : Fin 2) = 1 := by simpa using hBasis 0
  have hOne : b (1 : Fin 2) = zChartAlgebraY A B := by simpa using hBasis 1
  have hFormX (r : R) : algebraMap R (zChartAlgebra A B) r * zChartAlgebraX A B =
      (C r * X) • b (0 : Fin 2) := by
    calc
      _ = M (C r) * M X := rfl
      _ = M (C r * X) := (map_mul M _ _).symm
      _ = _ := by rw [hZero, Algebra.smul_def, mul_one]
  have hFormY (r : R) : algebraMap R (zChartAlgebra A B) r * zChartAlgebraY A B =
      C r • b (1 : Fin 2) := by
    calc
      _ = M (C r) * zChartAlgebraY A B := rfl
      _ = _ := by rw [hOne, Algebra.smul_def]
  have hX := congrArg Prod.fst h
  have hY := congrArg Prod.snd h
  dsimp only at hX hY
  simp only [hFormX] at hX
  simp only [hFormY] at hY
  have hPX : C ((u : R) ^ 2) * X = C ((v : R) ^ 2) * X := by
    have hp := congrArg (fun z => b.repr z (0 : Fin 2)) hX
    simpa [map_smul, Finsupp.smul_apply, smul_eq_mul] using hp
  have hPY : C ((u : R) ^ 3) = C ((v : R) ^ 3) := by
    have hp := congrArg (fun z => b.repr z (1 : Fin 2)) hY
    simpa [map_smul, Finsupp.smul_apply, smul_eq_mul] using hp
  have h₂ : (u : R) ^ 2 = (v : R) ^ 2 := by
    simpa only [coeff_C_mul_X, coeff_C_zero, ite_true] using
      congrArg (fun p : R[X] => p.coeff 1) hPX
  have h₃ : (u : R) ^ 3 = (v : R) ^ 3 := C_injective hPY
  apply Units.ext
  apply (v.isUnit.pow 2).mul_left_cancel
  calc
    _ = (u : R) ^ 3 := by rw [← h₂, pow_succ _ 2]
    _ = (v : R) ^ 3 := h₃
    _ = _ := pow_succ _ _

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
