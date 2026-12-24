import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.RawTrajectory

/-! Match Ionescu--Tulcea's forward append to the original head-recursive
finite prefixes. The only change is finite index bookkeeping. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.SourceConstruction
open MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal
open Common Common.Followup
open WP.V5.Brownian.TerminalDictionary

lemma measurable_snoc (h : ℕ) :
    Measurable (fun q : PrefixData h × SpineStep => (Fin.snoc q.1 q.2 : PrefixData (h+1))) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : PrefixData h × SpineStep → SpineStep))
  · simpa only [Fin.snoc_castSucc,Function.comp_def] using ((measurable_pi_apply j).comp (measurable_fst : Measurable (Prod.fst : PrefixData h × SpineStep → PrefixData h)))

def terminalStepKernel (h : ℕ) : Kernel (PrefixData (h+1)) SpineStep :=
  actualStepKernel.comap (fun p => validAngle (continuationType (p (Fin.last h))))
    (measurable_validAngle.comp (measurable_snd.fst.snd.comp (measurable_pi_apply (Fin.last h))))

instance terminalStepKernel_markov (h : ℕ) : IsMarkovKernel (terminalStepKernel h) := by
  unfold terminalStepKernel
  infer_instance

lemma terminalStepKernel_apply (h : ℕ) (p : PrefixData (h+1)) :
    terminalStepKernel h p = actualStepKernel (validAngle (continuationType (p (Fin.last h)))) := rfl

lemma ordered_integral_cons (h : ℕ) (θ : SpineType)
    (f : PrefixData (h+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,f p ∂orderedPrefixKernel (h+1) θ) =
      ∫⁻ s, ∫⁻ p,f (Fin.cons s p)
        ∂orderedPrefixKernel h (validAngle (continuationType s)) ∂actualStepKernel θ := by
  rw [orderedPrefixKernel_succ,Kernel.lintegral_comp _ _ _ hf]
  apply lintegral_congr
  intro s
  have hc : Measurable (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))) :=
    (measurable_cons h).comp ((measurable_const : Measurable (fun _ : PrefixData h => s)).prodMk measurable_id)
  rw [appendPrefixKernel_apply,lintegral_map hf hc]

lemma ordered_integral_one (θ : SpineType)
    (f : PrefixData 1 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,f p ∂orderedPrefixKernel 1 θ) =
      ∫⁻ s,f (fun _ => s) ∂actualStepKernel θ := by
  rw [ordered_integral_cons 0 θ f hf]
  apply lintegral_congr
  intro s
  rw [orderedPrefixKernel_zero,Kernel.deterministic_apply,lintegral_dirac']
  · congr 1
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  · exact hf.comp ((measurable_cons 0).comp (measurable_const.prodMk measurable_id))

lemma measurable_forwardTest (h : ℕ) (f : PrefixData (h+2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p : PrefixData (h+1) =>
      ∫⁻ s,f (Fin.snoc p s) ∂terminalStepKernel h p) :=
  (hf.comp (measurable_snoc (h+1))).lintegral_kernel_prod_right'

lemma ordered_integral_forward (h : ℕ) (θ : SpineType)
    (f : PrefixData (h+2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,f p ∂orderedPrefixKernel (h+2) θ) =
      ∫⁻ p, ∫⁻ s,f (Fin.snoc p s) ∂terminalStepKernel h p
        ∂orderedPrefixKernel (h+1) θ := by
  induction h generalizing θ with
  | zero =>
    rw [ordered_integral_cons 1 θ f hf,
      ordered_integral_one θ _ (measurable_forwardTest 0 f hf)]
    apply lintegral_congr
    intro s
    have hs : Measurable (fun p : PrefixData 1 => f (Fin.cons s p)) :=
      hf.comp ((measurable_cons 1).comp (measurable_const.prodMk measurable_id))
    rw [ordered_integral_one _ (fun p : PrefixData 1 => f (Fin.cons s p)) hs,
      terminalStepKernel_apply]
    apply lintegral_congr
    intro t
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have hj : j=0 := Fin.eq_zero j
      subst j
      rfl
  | succ h ih =>
    rw [ordered_integral_cons (h+2) θ f hf,
      ordered_integral_cons (h+1) θ _ (measurable_forwardTest (h+1) f hf)]
    apply lintegral_congr
    intro s
    have hs : Measurable (fun p : PrefixData (h+2) => f (Fin.cons s p)) :=
      hf.comp ((measurable_cons (h+2)).comp (measurable_const.prodMk measurable_id))
    rw [ih _ (fun p : PrefixData (h+2) => f (Fin.cons s p)) hs]
    apply lintegral_congr
    intro p
    simp only [terminalStepKernel_apply,Fin.cons_last]
    apply lintegral_congr
    intro t
    rw [Fin.cons_snoc_eq_snoc_cons]

end WP.V5.Brownian.BC.SourceConstruction
