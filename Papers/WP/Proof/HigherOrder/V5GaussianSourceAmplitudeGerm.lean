import Papers.WP.Proof.HigherOrder.V5GaussianSourcePhaseTrace
import Papers.WP.Proof.Volumes.CriticalAmplitudePhysicalGerm

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

def ActualGaussianUnits.amplitudeDifference {d : ℝ} (F : ActualGaussianUnits d)
    (Q : ℂ → ℂ) (p : ℕ) (Y J : ℂ) : ℂ :=
  Complex.exp (((p:ℂ)/2)*Complex.log (((y₀:ℂ)-J)/((y₀:ℂ)-Y)))*
    F.kernel.amplitudeUnit Q p ((y₀:ℂ)-J)/F.kernel.amplitudeUnit Q p ((y₀:ℂ)-Y)

lemma actual_amplitude_difference_physical {d : ℝ} (F : ActualGaussianUnits d)
    (Q : ℂ → ℂ) (hQphys : ∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ))
    (p : ℕ) (Y J : ℝ) (hY : Y ∈ Ioo (0:ℝ) y₀) (hJ : J ∈ Ioo (0:ℝ) y₀) :
    F.amplitudeDifference Q p Y J=((extractionB p (XR J)/extractionB p (XR Y):ℝ):ℂ) := by
  let δ : ℝ := y₀-Y
  let ε : ℝ := y₀-J
  have hδ : δ ∈ Ioo (0:ℝ) y₀ := ⟨sub_pos.mpr hY.2,sub_lt_self _ hY.1⟩
  have hε : ε ∈ Ioo (0:ℝ) y₀ := ⟨sub_pos.mpr hJ.2,sub_lt_self _ hJ.1⟩
  let q₀ : ℂ × ℂ → ℂ := fun _ => (ε:ℂ)/(δ:ℂ)
  have hδn : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
  have hq : (δ:ℂ)*q₀ ((δ:ℂ),0)=(ε:ℂ) := by dsimp only [q₀];field_simp
  have hh := F.kernel.jointAmplitude_physical_at Q p q₀ δ ε 0 hδ.1 hε.1 hq
    (actual_amplitude_unit_full_physical F Q hQphys p δ hδ)
    (actual_amplitude_unit_full_physical F Q hQphys p ε hε)
  have hbackY : y₀-δ=Y := sub_sub_cancel y₀ Y
  have hbackJ : y₀-ε=J := sub_sub_cancel y₀ J
  rw [hbackY,hbackJ,←extractionB_ratio_parameter p Y J ⟨hY.1.le,hY.2⟩ ⟨hJ.1.le,hJ.2⟩] at hh
  rw [←hh]
  dsimp only [ActualGaussianUnits.amplitudeDifference,CriticalKernelUnits.jointAmplitude]
  rw [hq]
  simp only [q₀,δ,ε,Complex.ofReal_sub]

lemma actual_amplitude_difference_analytic (a : ℝ) (ha : 0 < a)
    (F : ActualGaussianUnits (y₀-a)) (D : Set ℂ) (Q : ℂ → ℂ)
    (hD : ∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D) (hQ : AnalyticOnNhd ℂ Q D)
    (hQ0 : Q 0=1) (hQphys : ∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ))
    (p : ℕ) (Y : ℝ) (hY : Y ∈ Ico a y₀) :
    AnalyticAt ℂ (F.amplitudeDifference Q p Y) (Y:ℂ) := by
  let δ : ℝ := y₀-Y
  have hδ : δ ∈ Icc (0:ℝ) (y₀-a) := ⟨(sub_pos.mpr hY.2).le,sub_le_sub_left hY.1 y₀⟩
  have hδcast : (y₀:ℂ)-(Y:ℂ)=(δ:ℂ) := by simp only [δ,Complex.ofReal_sub]
  obtain ⟨hamp,hampn⟩ := actual_amplitude_unit_at_physical F (sub_lt_self _ ha) D Q hD hQ hQ0 hQphys p δ hδ
  have hδn : (y₀:ℂ)-(Y:ℂ) ≠ 0 := by
    rw [hδcast]
    exact_mod_cast (sub_pos.mpr hY.2).ne'
  have hlog : AnalyticAt ℂ (fun J : ℂ => Complex.log (((y₀:ℂ)-J)/((y₀:ℂ)-(Y:ℂ)))) (Y:ℂ) :=
    (analyticAt_clog (by rw [div_self hδn];simp)).comp
      (f := fun J : ℂ => ((y₀:ℂ)-J)/((y₀:ℂ)-(Y:ℂ))) (x := (Y:ℂ))
      ((analyticAt_const.sub analyticAt_id).div_const)
  have hshift := hamp.comp_of_eq (analyticAt_const.sub analyticAt_id) hδcast
  exact (((analyticAt_const.mul hlog).cexp).mul hshift).div_const

lemma actual_source_amplitude_parameter_germ (a : ℝ) (ha : 0 < a)
    (F : ActualGaussianUnits (y₀-a)) (D : Set ℂ) (Q : ℂ → ℂ)
    (hD : ∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D) (hQ : AnalyticOnNhd ℂ Q D)
    (hQ0 : Q 0=1) (hQphys : ∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ))
    (p : ℕ) (U : Set ℂ) (Bc : ℂ → ℂ) (hBc : AnalyticOnNhd ℂ Bc U)
    (hUphys : ∀ x ∈ Ico (0:ℝ) xCritical, (x:ℂ) ∈ U)
    (hBcphys : ∀ x ∈ Ico (0:ℝ) xCritical, Bc (x:ℂ)=(extractionB p x:ℂ))
    (Y : ℝ) (hY : Y ∈ Ico a y₀) :
    F.amplitudeDifference Q p Y =ᶠ[𝓝 (Y:ℂ)] (fun J : ℂ => Bc (X J)/Bc (X Y)) := by
  have hYi : Y ∈ Ioo (0:ℝ) y₀ := ⟨ha.trans_le hY.1,hY.2⟩
  have hxY : XR Y ∈ Ico (0:ℝ) xCritical :=
    ⟨XR_nonneg_interior Y ⟨hYi.1.le,hYi.2⟩,XR_strictMonoOn hYi.2.le (by simp) hYi.2⟩
  have hXY : X (Y:ℂ) ∈ U := by rw [X_eq_ofReal_XR];exact hUphys _ hxY
  apply gaussian_complex_germ_of_real_trace _ _ Y
    (actual_amplitude_difference_analytic a ha F D Q hD hQ hQ0 hQphys p Y hY)
    (((hBc _ hXY).comp (f := X) (x := (Y:ℂ)) (X_differentiable.analyticAt _)).div_const)
  filter_upwards [isOpen_Ioo.mem_nhds hYi] with J hJ
  have hxJ : XR J ∈ Ico (0:ℝ) xCritical :=
    ⟨XR_nonneg_interior J ⟨hJ.1.le,hJ.2⟩,XR_strictMonoOn hJ.2.le (by simp) hJ.2⟩
  change F.amplitudeDifference Q p Y J=Bc (X (J:ℂ))/Bc (X (Y:ℂ))
  rw [actual_amplitude_difference_physical F Q hQphys p Y J hYi hJ,
    X_eq_ofReal_XR,X_eq_ofReal_XR,hBcphys _ hxJ,hBcphys _ hxY,Complex.ofReal_div]

end WP.HigherOrder.V5
