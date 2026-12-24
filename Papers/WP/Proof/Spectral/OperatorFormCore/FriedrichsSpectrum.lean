import Papers.WP.Proof.Spectral.OperatorFormCore.FriedrichsInclusion
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The actual bottom of the Friedrichs spectrum via reciprocal
spectral mapping at the bounded Riesz resolvent. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.OperatorFormCore

open Set
open scoped Topology InnerProductSpace ENNReal
open WP.V5.Task2.CriticalMoving.PartialSpectral

universe u v
variable {D : Type u} {H : Type v}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inclusionResolvent_norm (j : D →L[ℂ] H) :
    ‖inclusionResolvent j‖ = ‖j‖^2 := by
  have h := j.adjoint.norm_adjoint_comp_self
  rw [ContinuousLinearMap.adjoint_adjoint,LinearIsometryEquiv.norm_map,
    ← sq] at h
  exact h

/-- The lower endpoint of the actual unbounded spectrum is obtained at
the largest positive spectral value of the bounded Riesz resolvent. -/
theorem inclusionOperator_isLeast_realSpectrum [Nontrivial H] (j : D →L[ℂ] H)
    (hInj : Function.Injective j) (hDense : DenseRange j) :
    IsLeast (realSpectrum (inclusionOperator j hInj hDense)) (‖inclusionResolvent j‖⁻¹ - 1) := by
  let A := inclusionOperator j hInj hDense
  let R := inclusionResolvent j
  have hRnonneg : 0 ≤ R :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_self_comp_adjoint j)
  have hRself : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg hRnonneg
  obtain ⟨hRight,hLeft⟩ := inclusionOperator_resolvent j hInj hDense
  have hRpos : 0 < ‖R‖ := by
    by_contra! hN
    have hZ : R = 0 := norm_eq_zero.mp (le_antisymm hN (norm_nonneg _))
    obtain ⟨b,hb⟩ := exists_ne (0 : H)
    obtain ⟨hDom,hA⟩ := hRight b
    change R b ∈ A.domain at hDom
    change A (⟨R b,hDom⟩ : A.domain) - (-1 : ℂ) • R b = b at hA
    have hZero : R b = 0 := by rw [hZ]; rfl
    have hx : (⟨R b,hDom⟩ : A.domain) = 0 := Subtype.ext hZero
    rw [hx,LinearPMap.map_zero,hZero,smul_zero,sub_zero] at hA
    exact hb hA.symm
  have hMinus : (-1 : ℝ) ∉ realSpectrum A := by
    intro hn
    apply hn
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using
      (show IsResolventAt A (-1 : ℂ) from ⟨R,hRight,hLeft⟩)
  change IsLeast (realSpectrum A) (‖R‖⁻¹ - 1)
  constructor
  · have hSpec : (‖R‖ : ℂ) ∈ spectrum ℂ R :=
      spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg R hRnonneg)
    change ¬ IsResolventAt A ((‖R‖⁻¹ - 1 : ℝ) : ℂ)
    intro hA
    have hShift : IsResolventAt A ((-1 : ℂ) + (‖R‖ : ℂ)⁻¹) := by
      convert hA using 2
      rw [← Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    exact bounded_resolvent_inverse_notMem_spectrum A (-1) (‖R‖ : ℂ)
      (Complex.ofReal_ne_zero.mpr hRpos.ne') R hRight hLeft hShift hSpec
  · intro lam hlam
    have hPlus : lam + 1 ≠ 0 := by
      intro h0
      have he : lam = -1 := by linarith
      exact hMinus (he ▸ hlam)
    have hz : (((lam+1)⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ R := by
      by_contra hn
      apply hlam
      have hShift := bounded_resolvent_inverse_shift_of_notMem_spectrum A (-1)
        (((lam+1)⁻¹ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (inv_ne_zero hPlus)) R hRight hLeft hn
      rw [← Complex.ofReal_inv, inv_inv, Complex.ofReal_add, Complex.ofReal_one] at hShift
      convert hShift using 2
      ring
    have hzR : (lam+1)⁻¹ ∈ spectrum ℝ R := by
      simpa only [Complex.reCLM_apply,Complex.ofReal_re] using hRself.spectrumRestricts.apply_mem hz
    have hzPos : 0 < (lam+1)⁻¹ :=
      lt_of_le_of_ne (spectrum_nonneg_of_nonneg hRnonneg hzR) (inv_ne_zero hPlus).symm
    have hzNorm : (lam+1)⁻¹ ≤ ‖R‖ := by
      simpa only [Real.norm_eq_abs,abs_of_pos hzPos] using spectrum.norm_le_norm_of_mem hzR
    have h := (inv_le_inv₀ hRpos hzPos).2 hzNorm
    rw [inv_inv] at h
    linarith

end WP.V5.Spectral.OperatorFormCore
