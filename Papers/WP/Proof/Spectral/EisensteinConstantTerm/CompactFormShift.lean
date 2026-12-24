import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! The shifted variational equation for an injective compact mass map.
This is the bounded operator on the closed form Hilbert space itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap Module.End

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded mass pairing on the same form Hilbert space. -/
def formMassSquare (J : D →L[ℂ] H) : D →L[ℂ] D := J.adjoint.comp J

theorem formMassSquare_compact (J : D →L[ℂ] H) (hJ : IsCompactOperator J) :
    IsCompactOperator (formMassSquare J) := hJ.clm_comp J.adjoint

theorem formMassSquare_selfAdjoint (J : D →L[ℂ] H) :
    IsSelfAdjoint (formMassSquare J) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  rw [formMassSquare,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

/-- For genuinely nonreal energy, the bounded shifted form equation is
invertible on the closed zero-mean form space. -/
theorem compact_form_shift_isUnit_of_nonreal (J : D →L[ℂ] H) (hJ : IsCompactOperator J)
    (z : ℂ) (hz : z.im ≠ 0) :
    IsUnit ((1 : D →L[ℂ] D) - (z+1) • formMassSquare J) := by
  let K := formMassSquare J
  let c := z+1
  have hcI : c.im ≠ 0 := by simpa [c,Complex.add_im] using hz
  have hc : c ≠ 0 := fun h => hcI (by simpa [h])
  have hInvI : (c⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hcI) ((Complex.normSq_pos.mpr hc).ne')
  have hK := formMassSquare_compact J hJ
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (formMassSquare_selfAdjoint J)
  have hNo : ¬ HasEigenvalue K.toLinearMap c⁻¹ := by
    intro hEig
    have hR := congrArg Complex.im (hSym.conj_eigenvalue_eq_self hEig)
    rw [Complex.conj_im] at hR
    exact hInvI (by linarith)
  have hResolvent : c⁻¹ ∈ resolventSet ℂ K :=
    (hK.hasEigenvalue_or_mem_resolventSet (inv_ne_zero hc)).resolve_left hNo
  have hUnit : IsUnit ((algebraMap ℂ (D →L[ℂ] D) c⁻¹) - K) := hResolvent
  have hcUnit : IsUnit (algebraMap ℂ (D →L[ℂ] D) c) :=
    (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ (D →L[ℂ] D))
  have hProd := hcUnit.mul hUnit
  rw [mul_sub,←map_mul,mul_inv_cancel₀ hc,map_one,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at hProd
  exact hProd

/-- The bounded form-shift equation and the original Hilbert variational
equation are literally equivalent for each candidate form vector. -/
theorem compact_form_shift_satisfies_variational_iff (J : D →L[ℂ] H)
    (z : ℂ) (f : H) (u : D) :
    (((1 : D →L[ℂ] D) - (z+1) • formMassSquare J) u = J.adjoint f) ↔
      ∀ v : D, ⟪v,u⟫_ℂ - (z+1)*⟪J v,J u⟫_ℂ = ⟪J v,f⟫_ℂ := by
  let T := (1 : D →L[ℂ] D) - (z+1) • formMassSquare J
  have hLeft (v : D) : ⟪v,T u⟫_ℂ = ⟪v,u⟫_ℂ - (z+1)*⟪J v,J u⟫_ℂ := by
    change ⟪v,u-(z+1) • J.adjoint (J u)⟫_ℂ = _
    rw [inner_sub_right,inner_smul_right,J.adjoint_inner_right]
  change T u = J.adjoint f ↔ _
  constructor
  · intro h v
    rw [←hLeft,h,J.adjoint_inner_right]
  · intro h
    apply ext_inner_left ℂ
    intro v
    rw [hLeft,J.adjoint_inner_right]
    exact h v

#print axioms compact_form_shift_isUnit_of_nonreal
#print axioms compact_form_shift_satisfies_variational_iff

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
