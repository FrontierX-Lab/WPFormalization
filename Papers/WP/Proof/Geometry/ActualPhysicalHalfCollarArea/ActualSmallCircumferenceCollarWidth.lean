import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualSimpleHalfCollarArea

/-! The paper's SMALL circumference actually leaves a full extra unit of
standard collar. No geometric-width or removed-area result is supplied as
an assumption. The sharp standard collar is the existing genuine one. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry

theorem sinh_le_self_mul_cosh (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := x) (fun r _ => Real.hasDerivAt_sinh r)
    (Real.continuous_cosh.intervalIntegrable 0 x)
  have hm := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hx
    (Real.continuous_cosh.intervalIntegrable 0 x)
    ((continuous_const : Continuous (fun _ : ℝ => Real.cosh x)).intervalIntegrable 0 x)
    (fun r hr => Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg hr.1, abs_of_nonneg hx]
      exact hr.2))
  simpa only [hFTC, Real.sinh_zero, sub_zero, intervalIntegral.integral_const,
    smul_eq_mul] using hm

theorem standard_collar_circumference_ge_two (ell : ℝ) (hell : 0 < ell) :
    2 ≤ ell * Real.cosh (Real.arsinh (1 / Real.sinh (ell / 2))) := by
  have hs : 0 < Real.sinh (ell / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : Real.cosh (Real.arsinh (1 / Real.sinh (ell / 2))) =
      Real.cosh (ell / 2) / Real.sinh (ell / 2) := by
    rw [Real.cosh_arsinh]
    have he : 1 + (1 / Real.sinh (ell / 2)) ^ 2 =
        (Real.cosh (ell / 2) / Real.sinh (ell / 2)) ^ 2 := by
      field_simp
      nlinarith [Real.cosh_sq_sub_sinh_sq (ell / 2)]
    rw [he, Real.sqrt_sq (div_nonneg (Real.cosh_pos _).le hs.le)]
  rw [hc, ← mul_div_assoc]
  apply (le_div_iff₀ hs).mpr
  have h := sinh_le_self_mul_cosh (ell / 2) (by positivity)
  nlinarith

theorem cosh_add_one_le (R : ℝ) : Real.cosh (R + 1) ≤ Real.exp 1 * Real.cosh R := by
  have hs : Real.sinh R ≤ Real.cosh R := by
    have h := Real.exp_pos (-R)
    rw [← Real.cosh_sub_sinh] at h
    linarith
  rw [Real.cosh_add]
  calc
    Real.cosh R * Real.cosh 1 + Real.sinh R * Real.sinh 1 ≤
        Real.cosh R * Real.cosh 1 + Real.cosh R * Real.sinh 1 := by
      have hsin : 0 ≤ Real.sinh (1 : ℝ) := Real.sinh_nonneg_iff.mpr (by norm_num)
      simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_right hs hsin)
        (Real.cosh R * Real.cosh 1)
    _ = Real.exp 1 * Real.cosh R := by rw [← mul_add, Real.cosh_add_sinh]; ring

theorem physical_trimming_outer_unit_lt_standard (ell b : ℝ) (hell : 0 < ell)
    (hb : ell < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    physicalTrimmingRadius ell b + 1 < Real.arsinh (1 / Real.sinh (ell / 2)) := by
  have hR := physicalTrimmingRadius_pos ell b hell hb
  have hw : 0 < Real.arsinh (1 / Real.sinh (ell / 2)) :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity)))
  have hcirc : ell * Real.cosh (physicalTrimmingRadius ell b + 1) ≤ (1 / 2 : ℝ) := by
    calc
      ell * Real.cosh (physicalTrimmingRadius ell b + 1) ≤
          ell * (Real.exp 1 * Real.cosh (physicalTrimmingRadius ell b)) :=
        mul_le_mul_of_nonneg_left (cosh_add_one_le _) hell.le
      _ = Real.exp 1 * b := by rw [mul_left_comm, physical_trimming_circumference ell b hell hb.le]
      _ ≤ Real.exp 1 * (2 * Real.exp 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hsmall (Real.exp_pos 1).le
      _ = 1 / 2 := by field_simp
  have hlt : Real.cosh (physicalTrimmingRadius ell b + 1) <
      Real.cosh (Real.arsinh (1 / Real.sinh (ell / 2))) := by
    have hstd := standard_collar_circumference_ge_two ell hell
    nlinarith
  have habs := Real.cosh_lt_cosh.mp hlt
  rwa [abs_of_nonneg (by linarith : 0 ≤ physicalTrimmingRadius ell b + 1),
    abs_of_nonneg hw.le] at habs

theorem actual_small_trimmed_half_collar_area (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (gamma : Γ) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (b : ℝ) (hb : translationLength gamma < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' axialClosedHalfCollarCell gamma hgamma
      (physicalTrimmingRadius (translationLength gamma) b)) =
      ENNReal.ofReal (Real.sqrt (b ^ 2 - translationLength gamma ^ 2)) ∧
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' axialClosedHalfCollarCell gamma hgamma
      (physicalTrimmingRadius (translationLength gamma) b)) ≤ ENNReal.ofReal b := by
  have hw := physical_trimming_outer_unit_lt_standard _ b
    (translationLength_pos gamma hgamma) hb hsmall
  have hR : physicalTrimmingRadius (translationLength gamma) b <
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2)) := by linarith
  have harea := actual_simple_trimmed_half_collar_area Γ f hf F hF gamma hend hgamma b hb hR
  refine ⟨harea, ?_⟩
  rw [harea]
  apply ENNReal.ofReal_le_ofReal
  rw [← physical_trimmed_half_area_eq _ b (translationLength_pos gamma hgamma) hb.le]
  exact physical_trimmed_half_area_le _ b (translationLength_pos gamma hgamma) hb.le

end WP.V5.Stage1.FermiCollar
