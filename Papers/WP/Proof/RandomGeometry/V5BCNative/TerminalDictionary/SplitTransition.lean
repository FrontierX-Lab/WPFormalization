import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.ExactStep

/-! Tonelli on the literal oriented split, with its strict triangle boundaries
removed only as Lebesgue null sets. This proves the actual transition marginal. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.TerminalDictionary
open MeasureTheory Set
open scoped ENNReal
open WP.V5.Brownian.BC BC.Common BC.Common.Followup SpineKernel
open StationaryAnalytic AnalyticClosure BC.CoefficientRoot

lemma split_inner_exact (θ:SpineType) (b:ℝ) (hb:b∈Ico 0 Real.pi) :
    2*(∫⁻ a:ℝ,ENNReal.ofReal (orientedSplitDensity θ.val a b)) =
      ENNReal.ofReal (spineTransitionDensity θ.val b) := by
  have he : (fun a:ℝ=>ENNReal.ofReal (orientedSplitDensity θ.val a b)) =ᵐ[volume]
      (Icc (max 0 (θ.val-b)) (Real.pi-b)).indicator
        (fun a=>ENNReal.ofReal (Fcrit a*H b/H θ.val)) := by
    have hne (x:ℝ) : ∀ᵐ a:ℝ ∂volume,a≠x := by
      rw [ae_iff]
      simp
    filter_upwards [hne (θ.val-b),hne (Real.pi-b)] with a ha hπ
    have hg : (0≤a ∧ 0≤b ∧ θ.val<a+b ∧ a+b<Real.pi) ↔
        a∈Icc (max 0 (θ.val-b)) (Real.pi-b) := by
      constructor
      · intro h
        exact ⟨max_le h.1 (by linarith [h.2.2.1]),by linarith [h.2.2.2]⟩
      · intro h
        have h0:0≤a:=(le_max_left _ _).trans h.1
        have hl:θ.val-b≤a:=(le_max_right _ _).trans h.1
        exact ⟨h0,hb.1,by have hh:=lt_of_le_of_ne hl (Ne.symm ha); linarith,
          by have hh:=lt_of_le_of_ne h.2 hπ; linarith⟩
    simp only [orientedSplitDensity]
    by_cases h:0≤a ∧ 0≤b ∧ θ.val<a+b ∧ a+b<Real.pi
    · rw [ite_eq_left h,indicator_of_mem (hg.mp h)]
    · rw [ite_eq_right h,ENNReal.ofReal_zero,indicator_of_notMem (mt hg.mpr h)]
  have hi : IntegrableOn (fun a:ℝ=>Fcrit a*H b/H θ.val)
      (Icc (max 0 (θ.val-b)) (Real.pi-b)) :=
    ((AnalyticClosure.actual_Fcrit_continuous.mul_const _).div_const _).continuousOn.integrableOn_Icc
  have hn : 0≤ᵐ[volume.restrict (Icc (max 0 (θ.val-b)) (Real.pi-b))]
      (fun a:ℝ=>Fcrit a*H b/H θ.val) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    have hF:0≤Fcrit a:=(criticalF_native_pos a
      ⟨(le_max_left _ _).trans ha.1,by linarith [ha.2,hb.1]⟩).le
    exact div_nonneg (mul_nonneg hF (criticalH_native_pos b hb).le)
      (criticalH_native_pos θ.val θ.property).le
  rw [lintegral_congr_ae he,lintegral_indicator measurableSet_Icc,
    ←ofReal_integral_eq_lintegral_ofReal hi hn,
    ←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [spineTransitionDensity,integral_div,integral_mul_const]
  ring

lemma split_inner_zero (θ b:ℝ) (hb:b∉Ico 0 Real.pi) :
    (∫⁻ a:ℝ,ENNReal.ofReal (orientedSplitDensity θ a b))=0 := by
  have hz (a:ℝ) : ENNReal.ofReal (orientedSplitDensity θ a b)=0 := by
    have hg:¬(0≤a ∧ 0≤b ∧ θ<a+b ∧ a+b<Real.pi) := by
      intro h
      exact hb ⟨h.2.1,by linarith [h.1,h.2.2.2]⟩
    simp only [orientedSplitDensity,ite_eq_right hg,ENNReal.ofReal_zero]
  simp only [hz,lintegral_zero]

lemma split_transition_lintegral (θ:SpineType) (f:ℝ→ℝ≥0∞) (hf:Measurable f) :
    2*(∫⁻ ab,f ab.2 ∂splitAngleMeasure θ.val)=
      ∫⁻ b,f b ∂spineTransitionMeasure θ := by
  have hd:=split_density_measurable θ.val
  rw [splitAngleMeasure,lintegral_withDensity_eq_lintegral_mul volume hd
    (g:=fun ab:ℝ×ℝ=>f ab.2) (hf.comp measurable_snd)]
  change 2*(∫⁻ ab:ℝ×ℝ,ENNReal.ofReal (orientedSplitDensity θ.val ab.1 ab.2)*f ab.2)=_
  rw [Measure.volume_eq_prod,lintegral_prod_symm
    (fun ab:ℝ×ℝ=>ENNReal.ofReal (orientedSplitDensity θ.val ab.1 ab.2)*f ab.2)
    (hd.mul (hf.comp measurable_snd)).aemeasurable]
  have he : (∫⁻ b:ℝ,∫⁻ a:ℝ,ENNReal.ofReal (orientedSplitDensity θ.val a b)*f b)=
      ∫⁻ b:ℝ,(∫⁻ a:ℝ,ENNReal.ofReal (orientedSplitDensity θ.val a b))*f b := by
    apply lintegral_congr
    intro b
    exact lintegral_mul_const (f b) (hd.comp (measurable_id.prodMk measurable_const))
  rw [he,←lintegral_const_mul' _ _ (by norm_num)]
  have hp : Measurable (fun b:ℝ=>ENNReal.ofReal (spineTransitionDensity θ.val b)) :=
    (measurable_spineTransitionDensity.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [spineTransitionMeasure,lintegral_withDensity_eq_lintegral_mul _ hp hf,
    ←lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro b
  by_cases hb:b∈Ico 0 Real.pi
  · rw [indicator_of_mem hb,←mul_assoc,split_inner_exact θ b hb]
    rfl
  · rw [indicator_of_notMem hb,split_inner_zero θ.val b hb,zero_mul,mul_zero]

lemma step_transition_lintegral (θ:SpineType) (f:ℝ→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ s,f (continuationType s) ∂spineStepMeasure θ.val)=
      ∫⁻ b,f b ∂spineTransitionMeasure θ := by
  rw [step_continuation_lintegral θ.val f hf,split_transition_lintegral θ f hf]

lemma step_transition_map (θ:SpineType) :
    (spineStepMeasure θ.val).map continuationType=spineTransitionMeasure θ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map (g:=continuationType) hf measurable_snd.fst.snd,
    step_transition_lintegral θ f hf]

end WP.V5.Brownian.TerminalDictionary
