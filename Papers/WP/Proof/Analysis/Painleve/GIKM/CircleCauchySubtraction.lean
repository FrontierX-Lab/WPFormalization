import Papers.WP.Proof.Analysis.Painleve.GIKM.CircleCauchyPhysicalParameter
import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalClosedContourCauchyDensity

/-! Full-circle Cauchy subtraction on the original normalized angular measure. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex AddCircle Filter MeasureTheory Metric Set
open scoped Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem circleCauchyPoint_norm_sub (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (t : AddCircle (1 : ℝ)) : ‖circleCauchyPoint c R t - c‖ = R := by
  rw [circleCauchyPoint, add_sub_cancel_left, norm_mul, fourier_apply, Circle.norm_coe,
    mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

/-- The angular circle parametrization reaches every point at its physical radius. -/
theorem exists_circleCauchyPoint_norm (c z : ℂ) :
    ∃ t : AddCircle (1 : ℝ), circleCauchyPoint c ‖z - c‖ t = z := by
  by_cases h : z = c
  · subst z
    exact ⟨0, by simp [circleCauchyPoint]⟩
  · let s := ‖z - c‖
    have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    let u := (s : ℂ)⁻¹ * (z - c)
    have hu : ‖u‖ = 1 := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hs]
      exact inv_mul_cancel₀ hs.ne'
    let C := AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num : (1 : ℝ) ≠ 0)
    obtain ⟨t, ht⟩ := C.surjective (⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ : Circle)
    have ht' : fourier 1 t = u := by
      simpa only [C, AddCircle.homeomorphCircle_apply, ← fourier_one] using
        congrArg (fun v : Circle => (v : ℂ)) ht
    refine ⟨t, ?_⟩
    rw [circleCauchyPoint, ht']
    change c + (s : ℂ) * ((s : ℂ)⁻¹ * (z - c)) = z
    rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hs.ne'), one_mul, add_sub_cancel]

private theorem fourierCoeff_const_one (n : ℤ) :
    fourierCoeff (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) n =
      if n = 0 then 1 else 0 := by
  have h : (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) = fourier 0 := by
    funext t
    exact fourier_zero.symm
  rw [h, fourierCoeff_fourier]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [Pi.single_eq_of_ne hn, ite_eq_right hn]

/-- The oriented Cauchy transform on the same normalized physical circle. -/
def physicalCircleCauchy (c : ℂ) (R : ℝ) (f : AddCircle (1 : ℝ) → ℂ) (z : ℂ) : ℂ :=
  offContourCauchyIntegral haarAddCircle (circleCauchyPoint c R)
    (fun t => (circleCauchyPoint c R t - c) * f t) z

/-- The full oriented constant-density integral is one inside and zero outside. -/
theorem physicalCircleCauchy_one {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : ‖z - c‖ ≠ R) :
    physicalCircleCauchy c R (fun _ => 1) z = if ‖z - c‖ < R then 1 else 0 := by
  obtain ⟨t, ht⟩ := exists_circleCauchyPoint_norm c z
  have hOne : Integrable (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) haarAddCircle :=
    integrable_const _
  rcases lt_or_gt_of_ne hz with hi | ho
  · let r := ‖z - c‖ / R
    have hr₀ : 0 ≤ r := div_nonneg (norm_nonneg _) hR.le
    have hr₁ : r < 1 := (div_lt_one hR).mpr hi
    have hP : circleCauchyPoint c (R * r) t = z := by
      rw [show R * r = ‖z - c‖ by dsimp [r]; field_simp]
      exact ht
    rw [ite_eq_left hi, physicalCircleCauchy, offContourCauchyIntegral]
    simp only [mul_one]
    calc
      _ = ∫ y, insideCircleKernel r t y * (1 : ℂ) ∂haarAddCircle := by
        apply integral_congr_ae
        refine .of_forall fun y => ?_
        dsimp only
        rw [insideCircleKernel_eq_physical_fraction c hR, hP, mul_one]
      _ = _ := by
        rw [insideCircleIntegral_eq_tsum hr₀ hr₁ t hOne, tsum_eq_single 0]
        · simp [fourierCoeff_const_one]
        · intro n hn
          have hN : (n : ℤ) ≠ 0 := by exact_mod_cast hn
          rw [fourierCoeff_const_one, ite_eq_right hN, mul_zero]
  · let r := R / ‖z - c‖
    have hs := hR.trans ho
    have hr₀ : 0 < r := div_pos hR hs
    have hr₁ : r < 1 := (div_lt_one hs).mpr ho
    have hP : circleCauchyPoint c (R / r) t = z := by
      rw [show R / r = ‖z - c‖ by dsimp [r]; field_simp [hR.ne', hs.ne']]
      exact ht
    rw [ite_eq_right ho.not_gt, physicalCircleCauchy, offContourCauchyIntegral]
    simp only [mul_one]
    calc
      _ = ∫ y, outsideCircleKernel r t y * (1 : ℂ) ∂haarAddCircle := by
        apply integral_congr_ae
        refine .of_forall fun y => ?_
        dsimp only
        rw [outsideCircleKernel_eq_physical_fraction c hR, hP, mul_one]
      _ = _ := by
        rw [outsideCircleIntegral_eq_tsum hr₀ hr₁ t hOne]
        have hN (n : ℕ) : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [fourierCoeff_const_one, ite_eq_right (hN _), mul_zero, tsum_zero]

/-- The local inside-minus-outside analytic density is removed by the entire circle integral. -/
theorem physicalCircleCauchy_subtraction_germ {c p : ℂ} {R : ℝ} (hR : 0 < R)
    {f : AddCircle (1 : ℝ) → ℂ} (hf : Integrable f haarAddCircle)
    {A B : ℂ → ℂ} (hA : AnalyticAt ℂ A p) (hB : AnalyticAt ℂ B p)
    {r : ℝ} (hr : 0 < r)
    (hTrace : ∀ᵐ t ∂haarAddCircle, circleCauchyPoint c R t ∈ ball p r →
      f t = A (circleCauchyPoint c R t) - B (circleCauchyPoint c R t)) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E p ∧ ∀ᶠ z in 𝓝 p,
      (‖z - c‖ < R → A z - physicalCircleCauchy c R f z = E z) ∧
      (R < ‖z - c‖ → B z - physicalCircleCauchy c R f z = E z) := by
  let γ := circleCauchyPoint c R
  let w (t : AddCircle (1 : ℝ)) := γ t - c
  have hγ : Continuous γ := continuous_const.add (continuous_const.mul (map_continuous _))
  have hwC : Continuous w := hγ.sub continuous_const
  have hw : Integrable w haarAddCircle := hwC.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hwf : Integrable (fun t => w t * f t) haarAddCircle := by
    apply (hf.norm.const_mul R).mono' (hwC.aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    exact .of_forall fun t => by
      change ‖(circleCauchyPoint c R t - c) * f t‖ ≤ R * ‖f t‖
      rw [norm_mul, circleCauchyPoint_norm_sub c hR.le]
  let K := sphere c R
  have hγK : ∀ᵐ t ∂haarAddCircle, γ t ∈ K :=
    .of_forall fun t => by rw [mem_sphere, dist_eq_norm, circleCauchyPoint_norm_sub c hR.le]
  obtain ⟨D, hD, hEq⟩ := offContourCauchyIntegral_sub_local_density hγ.measurable hw hwf
    isClosed_sphere hγK (hA.sub hB) hr hTrace
  refine ⟨fun z => B z - D z, hB.sub hD, ?_⟩
  filter_upwards [hEq] with z hz
  have hK (h : ‖z - c‖ ≠ R) : z ∉ K := by
    intro he
    exact h (by simpa only [K, mem_sphere, dist_eq_norm] using he)
  have hConst : offContourCauchyIntegral haarAddCircle γ w z =
      physicalCircleCauchy c R (fun _ => 1) z := by simp [physicalCircleCauchy, w, γ]
  constructor
  · intro h
    have he := hz (hK h.ne)
    rw [hConst] at he
    change physicalCircleCauchy c R f z -
      (A z - B z) * physicalCircleCauchy c R (fun _ => 1) z = D z at he
    rw [physicalCircleCauchy_one hR h.ne, ite_eq_left h, mul_one] at he
    linear_combination -he
  · intro h
    have he := hz (hK h.ne')
    rw [hConst] at he
    change physicalCircleCauchy c R f z -
      (A z - B z) * physicalCircleCauchy c R (fun _ => 1) z = D z at he
    rw [physicalCircleCauchy_one hR h.ne', ite_eq_right h.not_gt, mul_zero, sub_zero] at he
    rw [he]

end WP.Analysis.PainleveCauchyActual
