import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! A fixed original generic projective line determines a normalized matrix. -/

noncomputable section
set_option autoImplicit false

open Matrix

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K L ι : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

/-- A matrix over the original algebraically closed field preserving the generic
line of a complete linear system is scalar if its generic coordinates are independent. -/
theorem actualGenericProjectiveMatrix_eq_smul_one (v : ι → L)
    (hv : LinearIndependent K v) (hne : ∃ i, v i ≠ 0)
    (B : Matrix ι ι K) (eigenvalue : L)
    (h : B.map (algebraMap K L) *ᵥ v = eigenvalue • v) :
    ∃ μ : K, B = μ • 1 := by
  have scalar_eq (a : L) :
      Matrix.scalar ι a = a • (1 : Matrix ι ι L) := by
    ext i j
    change Matrix.scalar ι a i j = a * (1 : Matrix ι ι L) i j
    by_cases e : i = j
    · subst j
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e]
  have hZero : (Matrix.scalar ι eigenvalue - B.map (algebraMap K L)) *ᵥ v = 0 := by
    rw [scalar_eq eigenvalue, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, sub_self]
  obtain ⟨i₀, hi₀⟩ := hne
  have hd := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hZero
    (mem_nonZeroDivisors_of_ne_zero hi₀)
  have hr : (B.charpoly.map (algebraMap K L)).IsRoot eigenvalue := by
    rw [← Matrix.charpoly_map, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    exact hd
  have hSplit := IsAlgClosed.splits B.charpoly
  obtain ⟨μ, rfl⟩ := hSplit.mem_range_of_isRoot B.charpoly_monic.ne_zero hr
  refine ⟨μ, Matrix.ext fun i j => ?_⟩
  apply (Fintype.linearIndependent_iffₛ.mp hv) (B i) ((μ • (1 : Matrix ι ι K)) i) _ j
  have hMap : (μ • (1 : Matrix ι ι K)).map (algebraMap K L) =
      (algebraMap K L μ) • (1 : Matrix ι ι L) := by
    ext x y
    change algebraMap K L (μ * (1 : Matrix ι ι K) x y) =
      algebraMap K L μ * (1 : Matrix ι ι L) x y
    by_cases e : x = y <;> simp [Matrix.one_apply, e]
  have hrhs : (μ • (1 : Matrix ι ι K)).map (algebraMap K L) *ᵥ v =
      (algebraMap K L μ) • v := by
    rw [hMap, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hRows := congrFun (h.trans hrhs.symm) i
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def] using hRows

/-- For the normalized original ambient matrix, the chosen unit entry fixes
the scalar of any first-order perturbation preserving its generic image line. -/
theorem actualGenericProjectiveMatrix_gaugeDisplacement_eq_zero (v : ι → L)
    (hv : LinearIndependent K v) (hne : ∃ i, v i ≠ 0)
    (A Ainv B : Matrix ι ι K) (hAA : A * Ainv = 1) (hAinvA : Ainv * A = 1)
    (eigenvalue : L)
    (h : B.map (algebraMap K L) *ᵥ v = eigenvalue • (A.map (algebraMap K L) *ᵥ v))
    (i j : ι) (hA : A i j = 1) (hB : B i j = 0) : B = 0 := by
  have hProd : (Ainv * B).map (algebraMap K L) *ᵥ v = eigenvalue • v := by
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, hAinvA, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  obtain ⟨μ, hμ⟩ :=
    actualGenericProjectiveMatrix_eq_smul_one v hv hne _ eigenvalue hProd
  have hBA : B = μ • A := calc
    B = (A * Ainv) * B := by rw [hAA, one_mul]
    _ = A * (Ainv * B) := mul_assoc _ _ _
    _ = μ • A := by rw [hμ, mul_smul_comm, mul_one]
  have h₀ := congrArg (fun M : Matrix ι ι K => M i j) hBA
  change B i j = μ * A i j at h₀
  rw [hB, hA, mul_one] at h₀
  rw [hBA, ← h₀, zero_smul]

end WP.AlgebraicGeometry.MarkedCurves
