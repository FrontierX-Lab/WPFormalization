import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Smooth radial exterior cutoffs admit an exact squared partition
with a compact interior cutoff. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped BigOperators ContDiff Topology

namespace WP.V5.Spectral.SchulzeExact

private def physicalEndCutoffAngle (A B r : ℝ) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition ((r - A) / (B - A))

/-- The exterior multiplier in the original physical radial coordinate. -/
def physicalEndExteriorCutoff (A B r : ℝ) : ℝ := Real.sin (physicalEndCutoffAngle A B r)

/-- The actual complementary interior multiplier with squared sum one. -/
def physicalEndInteriorCutoff (A B r : ℝ) : ℝ := Real.cos (physicalEndCutoffAngle A B r)

private theorem physicalEndCutoffAngle_contDiff (A B : ℝ) :
    ContDiff ℝ ∞ (physicalEndCutoffAngle A B) := by
  have hAffine : ContDiff ℝ ∞ (fun r : ℝ => (r - A) / (B - A)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp hAffine)

/-- Both exact members of the squared end partition are smooth. -/
theorem physical_end_cutoffs_contDiff (A B : ℝ) :
    ContDiff ℝ ∞ (physicalEndExteriorCutoff A B) ∧
      ContDiff ℝ ∞ (physicalEndInteriorCutoff A B) :=
  ⟨(physicalEndCutoffAngle_contDiff A B).sin, (physicalEndCutoffAngle_contDiff A B).cos⟩

/-- The two physical multipliers sum to one after taking the squared
localization on either side of the cut. -/
theorem physical_end_cutoffs_sq_add (A B r : ℝ) :
    physicalEndExteriorCutoff A B r ^ 2 + physicalEndInteriorCutoff A B r ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

theorem physical_end_cutoffs_left {A B r : ℝ} (hAB : A < B) (hr : r ≤ A) :
    physicalEndExteriorCutoff A B r = 0 ∧ physicalEndInteriorCutoff A B r = 1 := by
  have h : (r - A) / (B - A) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
    (sub_nonneg.mpr hAB.le)
  simp only [physicalEndExteriorCutoff,physicalEndInteriorCutoff,physicalEndCutoffAngle,
    Real.smoothTransition.zero_of_nonpos h,mul_zero,Real.sin_zero,Real.cos_zero,eq_self,and_self]

theorem physical_end_cutoffs_right {A B r : ℝ} (hAB : A < B) (hr : B ≤ r) :
    physicalEndExteriorCutoff A B r = 1 ∧ physicalEndInteriorCutoff A B r = 0 := by
  have h : 1 ≤ (r - A) / (B - A) := (le_div_iff₀ (sub_pos.mpr hAB)).mpr (by linarith)
  simp only [physicalEndExteriorCutoff,physicalEndInteriorCutoff,physicalEndCutoffAngle,
    Real.smoothTransition.one_of_one_le h,mul_one,Real.sin_pi_div_two,Real.cos_pi_div_two,
    eq_self,and_self]

theorem physical_end_interior_cutoff_nonneg (A B r : ℝ) :
    0 ≤ physicalEndInteriorCutoff A B r := by
  apply Real.cos_nonneg_of_mem_Icc
  refine ⟨?_,?_⟩
  · exact (by linarith only [Real.pi_pos] : -(Real.pi / 2) ≤ 0).trans
      (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))
  · simpa only [physicalEndCutoffAngle,mul_one] using mul_le_mul_of_nonneg_left
      (Real.smoothTransition.le_one _) (show 0 ≤ Real.pi / 2 by positivity)

/-- The genuine first radial derivative is supported in the compact
transition band shared by the waist family. -/
theorem physical_end_exterior_cutoff_deriv_tsupport {A B : ℝ} (hAB : A < B) :
    tsupport (deriv (physicalEndExteriorCutoff A B)) ⊆ Icc A B := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  by_contra h
  rcases lt_or_ge r A with hLeft | hRight
  · have hEq : physicalEndExteriorCutoff A B =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hLeft] with x hx
      exact (physical_end_cutoffs_left hAB (mem_Iio.mp hx).le).1
    exact hr (hEq.deriv_eq.trans (deriv_const r 0))
  · have hR : B < r := lt_of_not_ge (fun h' => h ⟨hRight,h'⟩)
    have hEq : physicalEndExteriorCutoff A B =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hR] with x hx
      exact (physical_end_cutoffs_right hAB (mem_Ioi.mp hx).le).1
    exact hr (hEq.deriv_eq.trans (deriv_const r 1))

/-- Disjoint actual exterior end supports have a squared partition with
one common interior multiplier. -/
theorem physical_disjoint_end_square_partition {ι : Type*} (I : Finset ι)
    (χ θ : ι → ℝ) (hOne : ∀ i ∈ I, θ i ^ 2 + χ i ^ 2 = 1)
    (hZero : ∀ i ∈ I, θ i = 0 → χ i = 1)
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → θ i = 0 ∨ θ j = 0) :
    (∏ i ∈ I, χ i)^2 + ∑ i ∈ I, θ i^2 = 1 := by
  classical
  by_cases h : ∃ i ∈ I, θ i ≠ 0
  · obtain ⟨i,hi,hθ⟩ := h
    have hProd : ∏ j ∈ I, χ j = χ i := by
      apply Finset.prod_eq_single i
      · intro j hj hji
        exact hZero j hj ((hDisjoint j hj i hi hji).resolve_right hθ)
      · exact fun hn => False.elim (hn hi)
    have hSum : ∑ j ∈ I, θ j^2 = θ i^2 := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        rw [(hDisjoint j hj i hi hji).resolve_right hθ,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      · exact fun hn => False.elim (hn hi)
    rw [hProd,hSum,add_comm]
    exact hOne i hi
  · have hθ (i : ι) (hi : i ∈ I) : θ i = 0 := by
      by_contra hne
      exact h ⟨i,hi,hne⟩
    have hProd : ∏ i ∈ I, χ i = 1 := Finset.prod_eq_one (fun i hi => hZero i hi (hθ i hi))
    have hSum : ∑ i ∈ I, θ i^2 = 0 := Finset.sum_eq_zero fun i hi => by simp [hθ i hi]
    rw [hProd,hSum,one_pow,add_zero]

end WP.V5.Spectral.SchulzeExact
