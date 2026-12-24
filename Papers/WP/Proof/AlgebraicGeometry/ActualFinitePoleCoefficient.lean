import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Polynomial.Reverse

/-! A finite-dimensional obstruction has a monic polynomial
relation among the actual inverse-coordinate powers. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K B M : Type} [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module.Finite K M]

/-- A finite-dimensional obstruction kills a polynomial in the
inverse coordinate with a monic positive-degree pole part. -/
theorem exists_monic_positivePole_kernel (t : Bˣ) (l : B →ₗ[K] M) :
    ∃ P : Polynomial K, P.Monic ∧ 0 < P.natDegree ∧ P.coeff 0 = 0 ∧
      l (aeval (↑t⁻¹ : B) P) = 0 := by
  let mulX : Polynomial K →ₗ[K] Polynomial K :=
    { toFun := fun p => X * p
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun a b => mul_smul_comm _ _ _ }
  let L : Polynomial K →ₗ[K] M := l.comp ((aeval (↑t⁻¹ : B)).toLinearMap.comp mulX)
  have hKer : L.ker ≠ ⊥ := by
    intro h
    exact Polynomial.not_finite (FiniteDimensional.of_injective L (LinearMap.ker_eq_bot.mp h))
  obtain ⟨q,hq,hq0⟩ := L.ker.ne_bot_iff.mp hKer
  let r : Polynomial K := X * q
  have hr : r ≠ 0 := mul_ne_zero X_ne_zero hq0
  have hL : l (aeval (↑t⁻¹ : B) r) = 0 := hq
  let a := r.leadingCoeff⁻¹
  let P := a • r
  have hMonic : P.Monic := by
    change (a • r).Monic
    rw [smul_eq_C_mul, mul_comm]
    exact monic_mul_leadingCoeff_inv hr
  have hZero : P.coeff 0 = 0 := by
    simp [P, r, coeff_smul]
  have hDegree : 0 < P.natDegree := by
    have hEval : P.eval₂ (RingHom.id K) 0 = 0 := by
      rw [eval₂_id, ← coeff_zero_eq_eval_zero]
      exact hZero
    exact natDegree_pos_of_eval₂_root hMonic.ne_zero (RingHom.id K) hEval (fun _ h => h)
  exact ⟨P,hMonic,hDegree,hZero,by simp only [P, map_smul, hL, smul_zero]⟩

/-- Clearing the genuine positive power of a unit transforms a Laurent
pole polynomial into its reverse on the original coordinate. -/
theorem actualLaurentPole_clearDegree (t : Bˣ) (P : Polynomial K) :
    ((t : B) ^ P.natDegree) * aeval (↑t⁻¹ : B) P =
      aeval (t : B) P.reverse := by
  have hInv : ⅟(↑t⁻¹ : B) = (t : B) := by rw [invOf_units, inv_inv]
  have h := eval₂_reverse_mul_pow (algebraMap K B) (↑t⁻¹ : B) P
  rw [hInv] at h
  change aeval (t : B) P.reverse * (↑t⁻¹ : B) ^ P.natDegree = aeval (↑t⁻¹ : B) P at h
  rw [← h]
  calc
    _ = aeval (t : B) P.reverse * ((t : B) ^ P.natDegree * (↑t⁻¹ : B) ^ P.natDegree) := by ac_rfl
    _ = _ := by rw [← mul_pow, show (t : B) * (↑t⁻¹ : B) = 1 from t.mul_inv, one_pow, mul_one]

end WP.AlgebraicGeometry.MarkedCurves
