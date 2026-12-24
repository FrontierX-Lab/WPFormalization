import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.ActualAnnuli
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspObservation
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups ENNReal
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual normalized characteristic vector. The area proof parameters
refer only to this literal measurable set, with no total-area finiteness. -/
def normalizedObservationL2 (A : Set (ActualPDE.Surface Γ))
    (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A ≠ ⊤) :
    ActualPDE.L2Space Γ :=
  indicatorConstLp 2 hA hfin ((Real.sqrt ((ActualPDE.surfaceArea Γ A).toReal))⁻¹ : ℂ)

theorem normalizedObservationL2_coe (A : Set (ActualPDE.Surface Γ))
    (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A ≠ ⊤) :
    normalizedObservationL2 Γ A hA hfin =ᵐ[ActualPDE.surfaceArea Γ]
      ActualPDE.normalizedObservation Γ A := by
  apply (indicatorConstLp_coeFn).trans
  exact Filter.Eventually.of_forall (fun x => by
    simp [Set.indicator,ActualPDE.normalizedObservation])

theorem normalizedObservationL2_norm (A : Set (ActualPDE.Surface Γ))
    (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A ≠ ⊤)
    (hpos : 0 < ActualPDE.surfaceArea Γ A) :
    ‖normalizedObservationL2 Γ A hA hfin‖ = 1 := by
  have hp : 0 < (ActualPDE.surfaceArea Γ A).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  unfold normalizedObservationL2
  rw [norm_indicatorConstLp (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.toReal_ofNat,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [←Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne'

theorem positive_L2_setIntegral (A : Set (ActualPDE.Surface Γ))
    (hfin : ActualPDE.surfaceArea Γ A ≠ ⊤)
    (hpos : 0 < ActualPDE.surfaceArea Γ A)
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (huPos : ∀ x, 0 < (u x).re) :
    0 < (∫ x in A, u x ∂ActualPDE.surfaceArea Γ).re := by
  have hi : IntegrableOn u A (ActualPDE.surfaceArea Γ) :=
    (integrableOn_Lp_of_measure_ne_top (hu.toLp u) (by norm_num) hfin).congr
      (ae_restrict_of_ae hu.coeFn_toLp)
  change 0 < RCLike.re (∫ x in A, u x ∂ActualPDE.surfaceArea Γ)
  rw [←integral_re hi]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => (huPos x).le)) hi.re).mpr
  have hs : Function.support (fun x => (u x).re) = univ := by
    ext x
    simp [(huPos x).ne']
  simpa [hs] using hpos

theorem normalizedObservationL2_inner_pos (A : Set (ActualPDE.Surface Γ))
    (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A ≠ ⊤)
    (hpos : 0 < ActualPDE.surfaceArea Γ A)
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (huPos : ∀ x, 0 < (u x).re) :
    0 < (inner ℂ (normalizedObservationL2 Γ A hA hfin) (hu.toLp u)).re := by
  rw [normalizedObservationL2,L2.inner_indicatorConstLp_eq_inner_setIntegral]
  rw [integral_congr_ae (ae_restrict_of_ae hu.coeFn_toLp)]
  simp only [RCLike.inner_apply,Complex.conj_ofReal,←Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_pos (positive_L2_setIntegral Γ A hfin hpos u hu huPos)
    (inv_pos.mpr (Real.sqrt_pos.mpr (ENNReal.toReal_pos hpos.ne' hfin)))

end WP.V5.Stage1.CuspObservation
