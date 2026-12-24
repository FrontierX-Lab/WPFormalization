import Papers.WP.Proof.HigherOrder.V5GaussianSourceAmplitudeTrace

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma gaussian_parameter_segment_mean_lower (ν : ℝ) (hν : 0 < ν) :
    densityY ν ∈ Ioo (0:ℝ) y₀ ∧
      ∀ Y ∈ Ico (densityY ν) y₀, ν/2 ≤ Psi (XR Y) := by
  have hs := densityY_spec ν hν.le
  have hne : densityY ν ≠ 0 := by
    intro he
    have hd := hs.2
    rw [he,density_zero_value] at hd
    exact hν.ne' hd.symm
  have ha : 0 < densityY ν := lt_of_le_of_ne hs.1.1 (Ne.symm hne)
  refine ⟨⟨ha,hs.1.2⟩,?_⟩
  intro Y hY
  have hYi : Y ∈ Ico (0:ℝ) y₀ := ⟨(ha.trans_le hY.1).le,hY.2⟩
  have hd := density_strictMonoOn.monotoneOn hs.1 hYi hY.1
  rw [hs.2] at hd
  rw [Psi,inverseY_eq_of_root _ Y hY.2.le rfl]
  linarith only [hd]

/-- The ordinary all-real-h map of the SAME source supplies one full
Gaussian angle disk whenever its physical mean is bounded below. -/
lemma source_gaussian_angle_domain (U : Set ℂ) (cU : ℝ) (hcU : 0 < cU)
    (hmap : ∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let M := min h (h*Psi x)
      let σ := Real.sqrt (h*euler Psi x)
      ∀ w : ℂ, ‖w‖ ≤ cU*Real.sqrt M →
        (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧
        x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical)
    (η : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Ioo (0:ℝ) xCritical, η ≤ Psi x →
      ∀ u : ℂ, ‖u‖ ≤ ρ →
        (x:ℂ)*Complex.exp ((Complex.I*u)/(Real.sqrt (euler Psi x):ℂ)) ∈ U := by
  let ρ : ℝ := cU*Real.sqrt (min 1 η)
  have hρ : 0 < ρ := mul_pos hcU (Real.sqrt_pos.mpr (lt_min zero_lt_one hη))
  refine ⟨ρ,hρ,?_⟩
  intro x hx hmean u hu
  have hbound : ‖Complex.I*u‖ ≤ cU*Real.sqrt (min 1 (Psi x)) := by
    rw [norm_mul,Complex.norm_I,one_mul]
    exact hu.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_min le_rfl hmean)) hcU.le)
  simpa only [one_mul] using (hmap 1 le_rfl x hx (Complex.I*u) (by simpa only [one_mul] using hbound)).1

lemma actual_source_gaussian_angle_domain (ν : ℝ) (hν : 0 < ν)
    (F : ActualGaussianUnits (y₀-densityY ν)) (U : Set ℂ) (cU : ℝ) (hcU : 0 < cU)
    (hmap : ∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let M := min h (h*Psi x)
      let σ := Real.sqrt (h*euler Psi x)
      ∀ w : ℂ, ‖w‖ ≤ cU*Real.sqrt M →
        (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧
        x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ Y ∈ Ico (densityY ν) y₀, ∀ u : ℂ, ‖u‖ ≤ ρ →
      (XR Y:ℂ)*Complex.exp (Complex.I*u*F.inverseVariance Y) ∈ U := by
  obtain ⟨ρ,hρ,hangle⟩ := source_gaussian_angle_domain U cU hcU hmap (ν/2) (half_pos hν)
  obtain ⟨ha,hmean⟩ := gaussian_parameter_segment_mean_lower ν hν
  refine ⟨ρ,hρ,?_⟩
  intro Y hY u hu
  have hYi : Y ∈ Ioo (0:ℝ) y₀ := ⟨ha.1.trans_le hY.1,hY.2⟩
  have hx : XR Y ∈ Ioo (0:ℝ) xCritical := by
    refine ⟨?_,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
    simpa only [XR_zero] using XR_strictMonoOn y₀_pos.le hY.2.le hYi.1
  have hv := (F.normalizers_physical (densityY ν) ha.1 Y hY).1
  rw [hv,Complex.ofReal_inv,←div_eq_mul_inv]
  exact hangle (XR Y) hx (hmean Y hY) u hu

end WP.HigherOrder.V5
