import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.RealExtension
import Papers.WP.Proof.Coefficients.SaddleActionRegularity

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set Filter WP.Coefficients WP.Analysis
open scoped Topology

lemma log_profile_three : logDegreeProfile 3=0 := by
  norm_num [logDegreeProfile,saddleZeta_zero,H_zero,derivX_zero]

lemma unscaled_potential_zero : unscaledLogPotential 0=0 := by
  norm_num [unscaledLogPotential,H_zero,derivX_zero]

lemma log_profile_extension_formula (ζ χ : ℝ→ℝ)
    (hmatch : ∀ u∈Icc (0:ℝ) (3/2),ζ u=saddleZeta u ∧ χ u=saddleChi u)
    (α : ℝ) (hα : α∈Ioc (0:ℝ) 3) :
    logDegreeProfile α=2*unscaledLogPotential (ζ ((3-α)/2))+
      (3-α)*Real.log (2*χ ((3-α)/2))+3*Real.log 6-α*Real.log (2*α)-2*(3-α) := by
  have hu : (3-α)/2∈Icc (0:ℝ) (3/2) := by constructor <;>linarith [hα.1,hα.2]
  rw [(hmatch _ hu).1,(hmatch _ hu).2]
  by_cases he : α=3
  · subst α
    rw [log_profile_three]
    norm_num [saddleZeta_zero,unscaled_potential_zero]
  · have hp : 0<3-α := sub_pos.mpr (lt_of_le_of_ne hα.2 he)
    have hz := saddleZeta_pos ((3-α)/2) (by linarith) hu.2
    have hχ := saddleChi_mul_saddleZeta ((3-α)/2) hu
    have hr : (3-α)/saddleZeta ((3-α)/2)=2*saddleChi ((3-α)/2) := by
      field_simp
      nlinarith only [hχ]
    have hl : Real.log (3-α)-Real.log (saddleZeta ((3-α)/2))=
        Real.log (2*saddleChi ((3-α)/2)) := by
      rw [←Real.log_div hp.ne' hz.ne',hr]
    dsimp only [logDegreeProfile,unscaledLogPotential]
    nlinarith only [congrArg (fun x:ℝ => (3-α)*x) hl]

lemma log_profile_extension_continuous_three (ζ χ : ℝ→ℝ)
    (hζ : AnalyticAt ℝ ζ 0) (hχ : AnalyticAt ℝ χ 0)
    (hζ0 : ζ 0=0) (hχ0 : χ 0=1/5) :
    ContinuousAt (fun α : ℝ => 2*unscaledLogPotential (ζ ((3-α)/2))+
      (3-α)*Real.log (2*χ ((3-α)/2))+3*Real.log 6-α*Real.log (2*α)-2*(3-α)) 3 := by
  have hζc : ContinuousAt (fun α : ℝ => ζ ((3-α)/2)) 3 := by
    have hh : ContinuousAt ζ ((3-(3:ℝ))/2) := by simpa using hζ.continuousAt
    exact hh.comp (f := fun α : ℝ => (3-α)/2) (x := 3) ((continuousAt_const.sub continuousAt_id).div_const 2)
  have hχc : ContinuousAt (fun α : ℝ => χ ((3-α)/2)) 3 := by
    have hh : ContinuousAt χ ((3-(3:ℝ))/2) := by simpa using hχ.continuousAt
    exact hh.comp (f := fun α : ℝ => (3-α)/2) (x := 3) ((continuousAt_const.sub continuousAt_id).div_const 2)
  have hSc : ContinuousAt unscaledLogPotential (ζ ((3-(3:ℝ))/2)) := by
    simpa only [sub_self,zero_div,hζ0] using
      (unscaledLogPotential_hasDerivAt 0 ⟨le_rfl,(r_pos 0 ⟨le_rfl,y₀_pos⟩).le⟩).continuousAt
  have hSP := hSc.comp (f := fun α : ℝ => ζ ((3-α)/2)) (x := 3) hζc
  have hLP := (hχc.const_mul 2).log (by norm_num [hχ0])
  have hLa : ContinuousAt (fun α : ℝ => Real.log (2*α)) 3 :=
    (continuousAt_id.const_mul 2).log (by norm_num)
  exact ((((hSP.const_mul 2).add ((continuousAt_const.sub continuousAt_id).mul hLP)).add_const
    (3*Real.log 6)).sub (continuousAt_id.mul hLa)).sub ((continuousAt_const.sub continuousAt_id).const_mul 2)

lemma log_profile_derivative_at_top (ζ χ : ℝ→ℝ)
    (hζ : AnalyticAt ℝ ζ 0) (hχ : AnalyticAt ℝ χ 0)
    (hζ0 : ζ 0=0) (hχ0 : χ 0=1/5)
    (hmatch : ∀ u∈Icc (0:ℝ) (3/2),ζ u=saddleZeta u ∧ χ u=saddleChi u) :
    HasDerivWithinAt logDegreeProfile (-Real.log (adjacentProfileQ 3)) (Icc (0:ℝ) 3) 3 := by
  let F : ℝ→ℝ := fun α => 2*unscaledLogPotential (ζ ((3-α)/2))+
    (3-α)*Real.log (2*χ ((3-α)/2))+3*Real.log 6-α*Real.log (2*α)-2*(3-α)
  let Q : ℝ→ℝ := fun α => -Real.log (4*α*χ ((3-α)/2))
  have hFcont : ContinuousAt F 3 := log_profile_extension_continuous_three ζ χ hζ hχ hζ0 hχ0
  have hQcont : ContinuousAt Q 3 := by
    have hχc : ContinuousAt (fun α : ℝ => χ ((3-α)/2)) 3 := by
      have hh : ContinuousAt χ ((3-(3:ℝ))/2) := by simpa using hχ.continuousAt
      exact hh.comp (f := fun α : ℝ => (3-α)/2) (x := 3) ((continuousAt_const.sub continuousAt_id).div_const 2)
    exact (((continuousAt_id.const_mul 4).mul hχc).log (by norm_num [hχ0])).neg
  have hQeq (α : ℝ) (hα : α∈Icc (0:ℝ) 3) :
      -Real.log (adjacentProfileQ α)=Q α := by
    have hu : (3-α)/2∈Icc (0:ℝ) (3/2) := by constructor <;>linarith [hα.1,hα.2]
    dsimp only [Q,adjacentProfileQ]
    rw [(hmatch _ hu).2]
  have hval : F 3=logDegreeProfile 3 := (log_profile_extension_formula ζ χ hmatch 3 (by norm_num)).symm
  have hinterval : Ioo (0:ℝ) 3∈𝓝[<] (3:ℝ) := Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<3)
  have hfc : ContinuousWithinAt logDegreeProfile (Ioo (0:ℝ) 3) 3 := by
    have hh := hFcont.tendsto.mono_left (show 𝓝[Ioo (0:ℝ) 3] 3≤𝓝 3 from nhdsWithin_le_nhds)
    rw [hval] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact (log_profile_extension_formula ζ χ hmatch α ⟨hα.1,hα.2.le⟩).symm
  have hdlim : Tendsto (fun α : ℝ => deriv logDegreeProfile α) (𝓝[<] (3:ℝ))
      (𝓝 (-Real.log (adjacentProfileQ 3))) := by
    have hh := hQcont.tendsto.mono_left (show 𝓝[<] (3:ℝ)≤𝓝 3 from nhdsWithin_le_nhds)
    rw [←hQeq 3 (by norm_num)] at hh
    apply hh.congr'
    filter_upwards [hinterval] with α hα
    rw [(logDegreeProfile_hasDerivAt α hα).deriv]
    exact (hQeq α ⟨hα.1.le,hα.2.le⟩).symm
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun α hα => (logDegreeProfile_hasDerivAt α hα).differentiableAt.differentiableWithinAt)
    hfc hinterval hdlim).mono (fun _ hx => hx.2)

end WP.V5.CoefficientsVolume.SaddleExtension
