import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDualNumberScalarChange
import Mathlib.Data.Matrix.Mul

/-! A lifted matrix acts on the actual generic projective coordinate vector coefficientwise. -/

noncomputable section
set_option autoImplicit false

open Matrix TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K L ι : Type} [CommRing K] [CommRing L] [Algebra K L] [Fintype ι]

private abbrev ρ : K[ε] →ₐ[K] L[ε] :=
  actualDualNumberCoefficientMap (Algebra.ofId K L)

private abbrev constantVector (v : ι → L) : ι → L[ε] :=
  fun j => inl (v j)

private theorem rho_fst (z : K[ε]) : (ρ z : L[ε]).fst = algebraMap K L z.fst := by
  rw [ρ, actualDualNumberCoefficientMap, DualNumber.lift_apply_apply]
  change (inl (algebraMap K L z.fst) + inl (algebraMap K L z.snd) * ε : L[ε]).fst = _
  simp only [fst_add, fst_inl, fst_mul, DualNumber.fst_eps, mul_zero, add_zero]

private theorem rho_snd (z : K[ε]) : (ρ z : L[ε]).snd = algebraMap K L z.snd := by
  rw [ρ, actualDualNumberCoefficientMap, DualNumber.lift_apply_apply]
  change (inl (algebraMap K L z.fst) + inl (algebraMap K L z.snd) * ε : L[ε]).snd = _
  simp only [snd_add, snd_inl, DualNumber.snd_mul, fst_inl, DualNumber.fst_eps,
    DualNumber.snd_eps, mul_one, zero_mul, add_zero, zero_add]

/-- The forward generic coordinates reduce by the literal matrix reduction. -/
theorem actualDualNumberProjectiveMatrixReadout_fst
    (M : Matrix ι ι K[ε]) (v : ι → L) (i : ι) :
    (((M.map (ρ (K := K) (L := L))) *ᵥ constantVector v) i).fst =
      ((M.map fun z => algebraMap K L z.fst) *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, TrivSqZeroExt.fst_sum, fst_mul, Matrix.map_apply,
    rho_fst, constantVector, fst_inl]

/-- The forward generic coordinates have precisely the displacement matrix
applied to the original generic coordinate vector. -/
theorem actualDualNumberProjectiveMatrixReadout_snd
    (M : Matrix ι ι K[ε]) (v : ι → L) (i : ι) :
    (((M.map (ρ (K := K) (L := L))) *ᵥ constantVector v) i).snd =
      ((M.map fun z => algebraMap K L z.snd) *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
    Matrix.map_apply, rho_snd, constantVector, snd_inl, fst_inl, mul_zero, zero_add]

end WP.AlgebraicGeometry.MarkedCurves
