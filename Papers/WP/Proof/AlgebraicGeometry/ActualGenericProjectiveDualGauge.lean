import Papers.WP.Proof.AlgebraicGeometry.ActualGenericProjectiveMatrixGauge
import Mathlib.Algebra.DualNumber

/-! Reading a fixed generic projective point on the original dual-number chart. -/

noncomputable section
set_option autoImplicit false

open Matrix TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K L ι : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

/-- A true common generic chart supplies cross-product equations after reading
the dual-number coordinate arrows. They kill the normalized displacement. -/
theorem actualGenericProjectiveDualGauge_displacement_eq_zero (v : ι → L)
    (hv : LinearIndependent K v) (hne : ∃ i, v i ≠ 0)
    (A Ainv B : Matrix ι ι K) (hAA : A * Ainv = 1) (hAinvA : Ainv * A = 1)
    (w : ι → L[ε]) (hSnd : ∀ j, (w j).snd = (B.map (algebraMap K L) *ᵥ v) j)
    (pivot : ι) (hPivot : (A.map (algebraMap K L) *ᵥ v) pivot ≠ 0)
    (hCross : ∀ j, w j * (inl ((A.map (algebraMap K L) *ᵥ v) pivot) : L[ε]) =
      inl ((A.map (algebraMap K L) *ᵥ v) j) * w pivot)
    (i j : ι) (hA : A i j = 1) (hB : B i j = 0) : B = 0 := by
  let u := A.map (algebraMap K L) *ᵥ v
  let z := B.map (algebraMap K L) *ᵥ v
  let μ := z pivot / u pivot
  have hMu : z = μ • u := by
    funext k
    have he := congrArg (fun a : L[ε] => a.snd) (hCross k)
    simp only [DualNumber.snd_mul, snd_inl, fst_inl, mul_zero, zero_mul, zero_add,
      add_zero, hSnd] at he
    change z k * u pivot = u k * z pivot at he
    change z k = (z pivot / u pivot) * u k
    rw [div_mul_eq_mul_div, mul_comm (z pivot) (u k)]
    exact (eq_div_iff hPivot).mpr he
  exact actualGenericProjectiveMatrix_gaugeDisplacement_eq_zero v hv hne A Ainv B hAA hAinvA
    μ hMu i j hA hB

end WP.AlgebraicGeometry.MarkedCurves
