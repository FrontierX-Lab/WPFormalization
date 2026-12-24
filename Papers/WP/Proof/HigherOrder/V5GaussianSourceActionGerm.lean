import Papers.WP.Proof.HigherOrder.V5GaussianFullPhysicalUnits
import Papers.WP.Proof.Volumes.CriticalExtractionPhysical

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma gaussian_complex_germ_of_real_trace (f g : ℂ → ℂ) (Y : ℝ)
    (hf : AnalyticAt ℂ f (Y:ℂ)) (hg : AnalyticAt ℂ g (Y:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝 Y, f (t:ℂ)=g (t:ℂ)) : f =ᶠ[𝓝 (Y:ℂ)] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] Y) (𝓝[≠] (Y:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ Y := ne_of_gt ht
    simpa only [mem_compl_iff,mem_singleton_iff,ne_eq,Complex.ofReal_inj] using hne
  have hh : ∃ᶠ t : ℝ in 𝓝[>] Y, f (t:ℂ)=g (t:ℂ) :=
    (he.filter_mono nhdsWithin_le_nhds).frequently
  exact ht.frequently hh

lemma actual_extractionS_difference_full_physical {d : ℝ} (F : ActualGaussianUnits d)
    (δ ε : ℝ) (hδ : δ ∈ Ioo (0:ℝ) y₀) (hε : ε ∈ Ioo (0:ℝ) y₀) :
    ((extractionS (XR (y₀-ε))-extractionS (XR (y₀-δ)):ℝ):ℂ)=
      -(5/2:ℂ)*Complex.log ((ε:ℂ)/(δ:ℂ))-
        F.kernel.logZUnit (ε:ℂ)+F.kernel.logZUnit (δ:ℂ) := by
  have hYδ : y₀-δ ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hδ.2).le,sub_lt_self _ hδ.1⟩
  have hYε : y₀-ε ∈ Ico (0:ℝ) y₀ := ⟨(sub_pos.mpr hε.2).le,sub_lt_self _ hε.1⟩
  rw [extractionS_parameter_logZ _ hYδ,extractionS_parameter_logZ _ hYε,
    actual_logZ_unit_full_physical F δ hδ,actual_logZ_unit_full_physical F ε hε,
    ←Complex.ofReal_div,←Complex.ofReal_log (div_pos hε.1 hδ.1).le,
    Real.log_div hε.1.ne' hδ.1.ne']
  push_cast
  ring

def ActualGaussianUnits.actionDifference {d : ℝ} (F : ActualGaussianUnits d) (Y J : ℂ) : ℂ :=
  -(5/2:ℂ)*Complex.log (((y₀:ℂ)-J)/((y₀:ℂ)-Y))-
    F.kernel.logZUnit ((y₀:ℂ)-J)+F.kernel.logZUnit ((y₀:ℂ)-Y)

lemma actual_action_difference_physical {d : ℝ} (F : ActualGaussianUnits d)
    (Y J : ℝ) (hY : Y ∈ Ioo (0:ℝ) y₀) (hJ : J ∈ Ioo (0:ℝ) y₀) :
    F.actionDifference Y J=((extractionS (XR J)-extractionS (XR Y):ℝ):ℂ) := by
  have hδ : y₀-Y ∈ Ioo (0:ℝ) y₀ := ⟨sub_pos.mpr hY.2,sub_lt_self _ hY.1⟩
  have hε : y₀-J ∈ Ioo (0:ℝ) y₀ := ⟨sub_pos.mpr hJ.2,sub_lt_self _ hJ.1⟩
  simpa only [ActualGaussianUnits.actionDifference,Complex.ofReal_sub,sub_sub_cancel] using
    (actual_extractionS_difference_full_physical F (y₀-Y) (y₀-J) hδ hε).symm

lemma actual_action_difference_analytic {d : ℝ} (F : ActualGaussianUnits d)
    (Y : ℝ) (hY : Y < y₀) (hδF : ((y₀-Y:ℝ):ℂ) ∈ F.domain) :
    AnalyticAt ℂ (F.actionDifference Y) (Y:ℂ) := by
  have hδ : (y₀:ℂ)-(Y:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_sub]
    exact_mod_cast (sub_pos.mpr hY).ne'
  have hlog : AnalyticAt ℂ (fun J : ℂ => Complex.log (((y₀:ℂ)-J)/((y₀:ℂ)-(Y:ℂ)))) (Y:ℂ) :=
    (analyticAt_clog (by rw [div_self hδ];simp)).comp
      (f := fun J : ℂ => ((y₀:ℂ)-J)/((y₀:ℂ)-(Y:ℂ))) (x := (Y:ℂ))
      ((analyticAt_const.sub analyticAt_id).div_const)
  have hδF' : (y₀:ℂ)-(Y:ℂ) ∈ F.domain := by simpa only [Complex.ofReal_sub] using hδF
  have hJ := (F.logZUnit_analytic _ hδF').comp
    (f := fun J : ℂ => (y₀:ℂ)-J) (x := (Y:ℂ)) (analyticAt_const.sub analyticAt_id)
  exact ((analyticAt_const.mul hlog).sub hJ).add analyticAt_const

/-- The actual ordinary source action and the same kernel logarithms have
identical analytic parameter germs at every interior saddle. The identity
is proved from their actual real traces. -/
lemma actual_source_action_parameter_germ {d : ℝ} (F : ActualGaussianUnits d)
    (U : Set ℂ) (S : ℂ → ℂ) (hS : AnalyticOnNhd ℂ S U)
    (hUphys : ∀ x ∈ Ico (0:ℝ) xCritical, (x:ℂ) ∈ U)
    (hSphys : ∀ x ∈ Ico (0:ℝ) xCritical, S (x:ℂ)=(extractionS x:ℂ))
    (Y : ℝ) (hY : Y ∈ Ioo (0:ℝ) y₀) (hδF : ((y₀-Y:ℝ):ℂ) ∈ F.domain) :
    F.actionDifference Y =ᶠ[𝓝 (Y:ℂ)] (fun J : ℂ => S (X J)-S (X Y)) := by
  have hxY : XR Y ∈ Ico (0:ℝ) xCritical :=
    ⟨XR_nonneg_interior Y ⟨hY.1.le,hY.2⟩,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
  have hXY : X (Y:ℂ) ∈ U := by rw [X_eq_ofReal_XR];exact hUphys _ hxY
  apply gaussian_complex_germ_of_real_trace _ _ Y (actual_action_difference_analytic F Y hY.2 hδF)
    (((hS _ hXY).comp (f := X) (x := (Y:ℂ)) (X_differentiable.analyticAt _)).sub analyticAt_const)
  filter_upwards [isOpen_Ioo.mem_nhds hY] with J hJ
  have hxJ : XR J ∈ Ico (0:ℝ) xCritical :=
    ⟨XR_nonneg_interior J ⟨hJ.1.le,hJ.2⟩,XR_strictMonoOn hJ.2.le (by simp) hJ.2⟩
  change F.actionDifference Y J=S (X (J:ℂ))-S (X (Y:ℂ))
  rw [actual_action_difference_physical F Y J hY hJ,X_eq_ofReal_XR,X_eq_ofReal_XR,
    hSphys _ hxJ,hSphys _ hxY,Complex.ofReal_sub]

end WP.HigherOrder.V5
