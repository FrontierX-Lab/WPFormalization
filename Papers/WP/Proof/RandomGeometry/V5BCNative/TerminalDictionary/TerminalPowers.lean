import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.OrderedPrefixKernel

/-! The actual ordered-prefix terminal coordinate has the SAME actual angle
kernel iterates. No source, terminal-power identity or mixing bound is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.TerminalDictionary
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open WP.V5.Brownian.BC BC.Common BC.Common.Followup SpineKernel

lemma ordered_terminal_lintegral (h:ℕ) (θ:SpineType) (f:ℝ→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ p,f (prefixTerminal θ.val h p) ∂orderedPrefixKernel h θ)=
      ∫⁻ a:SpineType,f a.val ∂(actualSpineKernel^h) θ := by
  induction h generalizing θ with
  | zero =>
    rw [orderedPrefixKernel_zero,Kernel.deterministic_apply]
    change (∫⁻ _:PrefixData 0,f θ.val ∂Measure.dirac (fun i=>Fin.elim0 i))=
      ∫⁻ a:SpineType,f a.val ∂Kernel.id θ
    rw [lintegral_const,measure_univ,mul_one,Kernel.id_apply]
    exact (lintegral_dirac' θ
      (show Measurable (fun a:SpineType=>f a.val) from hf.comp measurable_subtype_coe)).symm
  | succ h ih =>
    have hm : Measurable (fun p:PrefixData (h+1)=>f (prefixTerminal θ.val (h+1) p)) :=
      hf.comp ((measurable_prefix_terminal (h+1)).comp
        ((measurable_const : Measurable (fun _:PrefixData (h+1)=>θ.val)).prodMk measurable_id))
    rw [orderedPrefixKernel_succ,Kernel.lintegral_comp _ _ _ hm]
    let q:ℝ→ℝ≥0∞:=fun b=>∫⁻ a:SpineType,f a.val ∂(actualSpineKernel^h) (validAngle b)
    have hq : Measurable q :=
      ((hf.comp measurable_subtype_coe).lintegral_kernel (κ:=actualSpineKernel^h)).comp measurable_validAngle
    have he : (∫⁻ s,∫⁻ p,f (prefixTerminal θ.val (h+1) p)
        ∂appendPrefixKernel h (orderedPrefixKernel h) s ∂actualStepKernel θ)=
        ∫⁻ s,q (continuationType s) ∂spineStepMeasure θ.val := by
      change (∫⁻ s,∫⁻ p,f (prefixTerminal θ.val (h+1) p)
        ∂appendPrefixKernel h (orderedPrefixKernel h) s ∂spineStepMeasure θ.val)=_
      apply lintegral_congr_ae
      filter_upwards [step_continuation_ae_valid θ] with s hs
      rw [appendPrefixKernel_apply,lintegral_map hm (show Measurable (Fin.cons s) from
        (measurable_cons h).comp (measurable_const.prodMk measurable_id))]
      change (∫⁻ p,f (prefixTerminal (continuationType s) h p)
        ∂orderedPrefixKernel h (validAngle (continuationType s)))=q (continuationType s)
      dsimp only [q]
      rw [validAngle_of_valid _ hs]
      exact ih ⟨continuationType s,hs⟩
    rw [he,step_transition_lintegral θ q hq,←actualSpineKernel_map θ,
      lintegral_map (g:=Subtype.val) hq measurable_subtype_coe]
    have heq : (fun a:SpineType=>q a.val)=
        (fun a:SpineType=>∫⁻ b:SpineType,f b.val ∂(actualSpineKernel^h) a) := by
      funext a
      simp only [q,validAngle_of_valid a.val a.property]
    rw [heq,pow_succ]
    exact (Kernel.lintegral_comp (actualSpineKernel^h) actualSpineKernel θ
      (hf.comp measurable_subtype_coe)).symm

theorem actual_prefix_terminal_map (θ:SpineType) (h:ℕ) :
    (prefixMeasure h θ.val).map (prefixTerminal θ.val h)=
      ((actualSpineKernel^h) θ).map (Subtype.val:SpineType→ℝ) := by
  rw [←orderedPrefixKernel_eq_actual h θ]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map (g:=prefixTerminal θ.val h) hf
      ((measurable_prefix_terminal h).comp (measurable_const.prodMk measurable_id)),
    lintegral_map hf measurable_subtype_coe]
  exact ordered_terminal_lintegral h θ f hf

end WP.V5.Brownian.TerminalDictionary
