import Papers.WP.Proof.HigherOrder.V5ActualGaussianAmplitude

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma actual_logZ_unit_full_physical {d : ℝ} (F : ActualGaussianUnits d)
    (δ : ℝ) (hδ : δ ∈ Ioo (0:ℝ) y₀) :
    F.kernel.logZUnit (δ:ℂ)=((Real.log (WP.Z (y₀-δ))-(5/2:ℝ)*Real.log δ:ℝ):ℂ) := by
  obtain ⟨hA,_ha,hr⟩ := F.physical δ hδ
  have hY : y₀-δ ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hδ.2).le,sub_lt_self _ hδ.1⟩
  have hApos := marked_A_pos (y₀-δ) ⟨hY.1,hY.2.le⟩
  have hapos := a_pos _ hY
  have hrpos := r_pos _ hY
  have hdn : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
  have hae : F.kernel.a₁ (δ:ℂ)=((WP.a (y₀-δ)/δ:ℝ):ℂ) := by
    push_cast
    exact (eq_div_iff hdn).mpr (by simpa only [mul_comm] using _ha.symm)
  have hre : F.kernel.r₁ (δ:ℂ)=((WP.r (y₀-δ)/δ:ℝ):ℂ) := by
    push_cast
    exact (eq_div_iff hdn).mpr (by simpa only [mul_comm] using hr.symm)
  rw [CriticalKernelUnits.logZUnit,hA,hae,hre,
    ←Complex.ofReal_log hApos.le,←Complex.ofReal_log (div_pos hapos hδ.1).le,
    ←Complex.ofReal_log (div_pos hrpos hδ.1).le]
  have he : Real.log (WP.Z (y₀-δ))=
      Real.log (WP.A (y₀-δ))+Real.log (WP.a (y₀-δ))+(3/2:ℝ)*Real.log (WP.r (y₀-δ)) := by
    simp only [WP.Z,Real.rpow_eq_pow]
    rw [Real.log_mul (mul_pos hApos hapos).ne' (Real.rpow_pos_of_pos hrpos _).ne',
      Real.log_mul hApos.ne' hapos.ne',Real.log_rpow hrpos]
  rw [he,Real.log_div hapos.ne' hδ.1.ne',Real.log_div hrpos.ne' hδ.1.ne']
  push_cast
  ring

lemma actual_amplitude_unit_full_physical {d : ℝ} (F : ActualGaussianUnits d)
    (Q : ℂ → ℂ) (hQphys : ∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ))
    (p : ℕ) (δ : ℝ) (hδ : δ ∈ Ioo (0:ℝ) y₀) :
    ((Real.rpow (r (y₀-δ)) ((p:ℝ)/2)*Real.sqrt (WP.A (y₀-δ)*Theta (y₀-δ)):ℝ):ℂ)=
      ((Real.rpow δ ((p:ℝ)/2):ℝ):ℂ)*F.kernel.amplitudeUnit Q p (δ:ℂ) := by
  obtain ⟨hA,_ha,hr⟩ := F.physical δ hδ
  have hY : y₀-δ ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hδ.2).le,sub_lt_self _ hδ.1⟩
  have hrpos := r_pos _ hY
  have hApos := marked_A_pos _ ⟨hY.1,hY.2.le⟩
  have hΘpos := marked_Theta_pos _ ⟨hY.1,hY.2.le⟩
  have hdn : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
  have hre : F.kernel.r₁ (δ:ℂ)=((r (y₀-δ)/δ:ℝ):ℂ) := by
    push_cast
    exact (eq_div_iff hdn).mpr (by simpa only [mul_comm] using hr.symm)
  rw [CriticalKernelUnits.amplitudeUnit,hA,hQphys δ ⟨hδ.1.le,hδ.2.le⟩,hre,←Complex.ofReal_mul,
    Complex.sqrt_of_nonneg (by exact_mod_cast (mul_pos hApos hΘpos).le)]
  simp only [Complex.ofReal_re]
  rw [←Complex.ofReal_log (div_pos hrpos hδ.1).le]
  have hpow : Complex.exp (((p:ℂ)/2)*((Real.log (r (y₀-δ)/δ):ℝ):ℂ))=
      ((Real.rpow (r (y₀-δ)/δ) ((p:ℝ)/2):ℝ):ℂ) := by
    rw [Real.rpow_eq_pow,Real.rpow_def_of_pos (div_pos hrpos hδ.1)]
    push_cast
    congr 1
    ring
  rw [hpow]
  have he : Real.rpow (r (y₀-δ)) ((p:ℝ)/2)=
      Real.rpow δ ((p:ℝ)/2)*Real.rpow (r (y₀-δ)/δ) ((p:ℝ)/2) := by
    rw [Real.rpow_eq_pow,Real.rpow_eq_pow,Real.rpow_eq_pow,←Real.mul_rpow hδ.1.le (div_pos hrpos hδ.1).le]
    congr 1
    field_simp [hδ.1.ne']
  rw [he]
  push_cast
  ring

end WP.HigherOrder.V5
