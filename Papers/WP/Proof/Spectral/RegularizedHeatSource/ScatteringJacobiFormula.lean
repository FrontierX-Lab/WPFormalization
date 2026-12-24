import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Jacobi's formula for a differentiable finite scattering matrix, with
the original complex derivative and determinant normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace WP.V5.Stage1.RegularizedHeat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem hasDerivAt_det_at_identity
    (F : ℂ→Matrix ι ι ℂ) (s : ℂ) (D : Matrix ι ι ℂ)
    (hI : F s=1)
    (hD : ∀ i j, HasDerivAt (fun z => F z i j) (D i j) s) :
    HasDerivAt (fun z => (F z).det) D.trace s := by
  let M (σ : Equiv.Perm ι) := ∑ i : ι, (∏ j ∈ Finset.univ.erase i, F s (σ j) j) • D (σ i) i
  have hTerm (σ : Equiv.Perm ι) :
      HasDerivAt (fun z => ∏ i : ι, F z (σ i) i) (M σ) s :=
    HasDerivAt.fun_finsetProd fun i _ => hD (σ i) i
  have hId : M 1=D.trace := by
    change (∑ i : ι, (∏ j ∈ Finset.univ.erase i, F s j j) • D i i)=D.trace
    simp [hI,Matrix.trace]
  have hO (σ : Equiv.Perm ι) (hσ : σ≠1) : M σ=0 := by
    have hx : ∃ k, σ k≠k := by
      by_contra! h
      exact hσ (Equiv.ext h)
    obtain ⟨k,hk⟩ := hx
    have hk' : σ (σ k)≠σ k := fun he => hk (σ.injective he)
    unfold M
    apply Finset.sum_eq_zero
    intro i _
    have hz : (∏ j ∈ Finset.univ.erase i, F s (σ j) j)=0 := by
      by_cases hi : k=i
      · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by simpa only [←hi] using hk,Finset.mem_univ _⟩)
        rw [hI,Matrix.one_apply_ne hk']
      · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
        rw [hI,Matrix.one_apply_ne hk]
    rw [hz,zero_smul]
  have hSum := HasDerivAt.fun_sum (u:=Finset.univ) (fun σ _ => (hTerm σ).const_smul (Equiv.Perm.sign σ))
  have hEq : (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • M σ)=D.trace := by
    rw [Finset.sum_eq_single 1]
    · simp [hId]
    · intro σ _ hσ
      rw [hO σ hσ,smul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hEq] at hSum
  simpa only [Matrix.det_apply,Pi.smul_apply] using hSum

/-- The logarithmic derivative of the determinant is the trace of the
inverse matrix times its original entrywise complex derivative. -/
theorem scattering_determinant_log_derivative_eq_trace
    (F : ℂ→Matrix ι ι ℂ) (s : ℂ) (D : Matrix ι ι ℂ)
    (hInv : (F s).det≠0)
    (hD : ∀ i j, HasDerivAt (fun z => F z i j) (D i j) s) :
    deriv (fun z => (F z).det) s / (F s).det = ((F s)⁻¹*D).trace := by
  classical
  let A := (F s)⁻¹
  let G (z : ℂ) := A*F z
  have hUnit : IsUnit (F s).det := isUnit_iff_ne_zero.mpr hInv
  have hI : G s=1 := Matrix.nonsing_inv_mul _ hUnit
  have hG (i j : ι) : HasDerivAt (fun z => G z i j) ((A*D) i j) s := by
    simp only [G,Matrix.mul_apply]
    exact HasDerivAt.fun_sum (fun k _ => (hD k j).const_mul (A i k))
  have hDet := (hasDerivAt_det_at_identity G s (A*D) hI hG).deriv
  change deriv (fun z => (A*F z).det) s=(A*D).trace at hDet
  simp only [Matrix.det_mul] at hDet
  rw [deriv_const_mul_field] at hDet
  have hA : A.det=(F s).det⁻¹ := by
    have he : A.det*(F s).det=1 := Matrix.det_nonsing_inv_mul_det _ hUnit
    exact mul_right_cancel₀ hInv (he.trans (inv_mul_cancel₀ hInv).symm)
  rw [hA] at hDet
  simpa only [div_eq_mul_inv,mul_comm] using hDet

end WP.V5.Stage1.RegularizedHeat
