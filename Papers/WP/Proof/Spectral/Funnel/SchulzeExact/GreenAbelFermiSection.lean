import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The transverse Fermi integral in the Abel-orbital Green formula. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Spectral.SchulzeExact

private theorem scaled_sin_open_image (R : ℝ) (hR : 0 < R) :
    (fun t => R * Real.sin t) '' Ioo (-(Real.pi/2)) (Real.pi/2) = Ioo (-R) R := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht' : t ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨ht.1.le,ht.2.le⟩
    have hπ : -(Real.pi / 2) ≤ Real.pi / 2 := neg_le_self (half_pos Real.pi_pos).le
    have hL := Real.strictMonoOn_sin (left_mem_Icc.mpr hπ) ht' ht.1
    have hU := Real.strictMonoOn_sin ht' (right_mem_Icc.mpr hπ) ht.2
    rw [Real.sin_neg,Real.sin_pi_div_two] at hL
    rw [Real.sin_pi_div_two] at hU
    exact ⟨by simpa only [mul_neg,mul_one] using mul_lt_mul_of_pos_left hL hR,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left hU hR⟩
  · intro hx
    have hL : -1 < x / R := (lt_div_iff₀ hR).mpr (by simpa only [neg_mul,one_mul] using hx.1)
    have hU : x / R < 1 := (div_lt_iff₀ hR).mpr (by simpa only [one_mul] using hx.2)
    refine ⟨Real.arcsin (x / R), ⟨Real.neg_pi_div_two_lt_arcsin.mpr hL,
      Real.arcsin_lt_pi_div_two.mpr hU⟩, ?_⟩
    change R * Real.sin (Real.arcsin (x / R)) = x
    rw [Real.sin_arcsin hL.le hU.le]
    exact mul_div_cancel₀ _ hR.ne'

/-- The integrable transverse square-root density has the exact
Fermi cross-section, including its physical π coefficient. -/
theorem green_abel_fermi_cross_section (a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    let R := Real.sqrt (C / a)
    let F (x : ℝ) := (Real.sqrt (C - a * x ^ 2))⁻¹
    IntegrableOn F (Ioo (-R) R) ∧ (∫ x in Ioo (-R) R, F x) = Real.pi / Real.sqrt a := by
  let R := Real.sqrt (C / a)
  let F (x : ℝ) := (Real.sqrt (C - a * x ^ 2))⁻¹
  let D := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let P (t : ℝ) := R * Real.sin t
  let P' (t : ℝ) := R * Real.cos t
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hC ha)
  have hP' (t : ℝ) : HasDerivAt P (P' t) t := (Real.hasDerivAt_sin t).const_mul R
  have hInj : InjOn P D := by
    intro x hx y hy hxy
    apply Real.strictMonoOn_sin.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
    exact mul_left_cancel₀ hR.ne' hxy
  have hImage : P '' D = Ioo (-R) R := scaled_sin_open_image R hR
  have hCeq : C = a * R ^ 2 := by
    change C = a * Real.sqrt (C / a) ^ 2
    rw [Real.sq_sqrt (div_nonneg hC.le ha.le)]
    exact (mul_div_cancel₀ _ ha.ne').symm
  have hConst (t : ℝ) (ht : t ∈ D) : |P' t| • F (P t) = (Real.sqrt a)⁻¹ := by
    have hCos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
    have hProd : 0 < R * Real.cos t := mul_pos hR hCos
    have hE : C - a * P t ^ 2 = a * (R * Real.cos t) ^ 2 := by
      rw [hCeq]
      dsimp only [P]
      linear_combination -(a * R ^ 2) * (Real.sin_sq_add_cos_sq t)
    have hRoot : Real.sqrt (C - a * P t ^ 2) = Real.sqrt a * (R * Real.cos t) := by
      rw [hE,Real.sqrt_mul ha.le,Real.sqrt_sq_eq_abs,abs_of_pos hProd]
    change |R * Real.cos t| * (Real.sqrt (C - a * P t ^ 2))⁻¹ = _
    rw [abs_of_pos hProd,hRoot,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hProd.ne',one_mul]
  have hD : MeasurableSet D := measurableSet_Ioo
  have hFinite : (volume : Measure ℝ) D ≠ ⊤ :=
    ((measure_mono Ioo_subset_Icc_self).trans_lt
      (isCompact_Icc (a := -(Real.pi/2)) (b := Real.pi/2)).measure_lt_top).ne
  have hInt : IntegrableOn (fun t => |P' t| • F (P t)) D :=
    (integrableOn_const (C := (Real.sqrt a)⁻¹) hFinite).congr_fun
      (fun t ht => (hConst t ht).symm) hD
  have hEqInt := (integrableOn_image_iff_integrableOn_abs_deriv_smul hD
    (fun t _ => (hP' t).hasDerivWithinAt) hInj F).mpr hInt
  have hEq := integral_image_eq_integral_abs_deriv_smul hD
    (fun t _ => (hP' t).hasDerivWithinAt) hInj F
  rw [hImage] at hEqInt hEq
  change IntegrableOn F (Ioo (-R) R) ∧ _
  refine ⟨hEqInt,?_⟩
  rw [hEq]
  have hCst : (∫ t in D, |P' t| • F (P t)) = ∫ _ in D, (Real.sqrt a)⁻¹ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with t ht using hConst t ht
  rw [hCst,setIntegral_const]
  change (volume : Measure ℝ).real D * (Real.sqrt a)⁻¹ = _
  simp only [measureReal_def,D,Real.volume_Ioo]
  rw [show Real.pi/2 - -(Real.pi/2) = Real.pi by ring, ENNReal.toReal_ofReal Real.pi_pos.le]
  rfl

end WP.V5.Spectral.SchulzeExact
