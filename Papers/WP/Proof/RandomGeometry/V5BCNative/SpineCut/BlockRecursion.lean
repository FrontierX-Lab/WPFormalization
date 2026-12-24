import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineCut.PrefixAvoidance

/-! Actual finite-prefix two-step recursion. It keeps the complete step
kernel and uses only its already proved literal ordered-prefix definition. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.SpineCut
open BC.Common TerminalDictionary

lemma measurable_cons_fixed (h : ℕ) (s : SpineStep) :
    Measurable (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact measurable_const
  · exact measurable_pi_apply j

open _root_.Classical in
lemma avoidance_block_recursion (n h : ℕ) (θ : SpineType) :
    orderedPrefixKernel (h+2) θ {p | noCrossings (n+1) (h+2) p}=
      ∫⁻ s,∫⁻ t,if (s,t)∈goodPair then 0 else
        orderedPrefixKernel h (stepType t) {p | noCrossings n h p}
        ∂actualStepKernel (stepType s) ∂actualStepKernel θ := by
  classical
  have hA:=measurableSet_noCrossings (n+1) (h+2)
  rw [orderedPrefixKernel_succ,Kernel.comp_apply' _ _ _ hA]
  apply lintegral_congr
  intro s
  rw [appendPrefixKernel_apply,Measure.map_apply (measurable_cons_fixed (h+1) s) hA]
  have hB:=hA.preimage (measurable_cons_fixed (h+1) s)
  rw [orderedPrefixKernel_succ,Kernel.comp_apply' _ _ _ hB]
  apply lintegral_congr
  intro t
  rw [appendPrefixKernel_apply,Measure.map_apply (measurable_cons_fixed h t) hB]
  change orderedPrefixKernel h (stepType t)
    {p | noCrossings (n+1) (h+2) (Fin.cons s (Fin.cons t p))}=_
  by_cases hg : (s,t)∈goodPair
  · rw [ite_eq_left hg]
    have he : {p : PrefixData h | noCrossings (n+1) (h+2) (Fin.cons s (Fin.cons t p))}=∅ := by
      ext p
      simp only [mem_ofPred_eq,noCrossings_cons2,hg,not_true_eq_false,false_and,mem_empty_iff_false]
    rw [he,measure_empty]
  · rw [ite_eq_right hg]
    congr 1
    ext p
    simp only [mem_ofPred_eq,noCrossings_cons2,hg,not_false_eq_true,true_and]

/-- Every prefix length with n complete two-step blocks has the same actual
geometric avoidance bound. No stationarity or independence is assumed. -/
lemma avoidance_power_bound (q : ℝ) (hq : 0≤q)
    (hbad : ∀ θ : SpineType,pairLaw θ goodPairᶜ≤ENNReal.ofReal q) :
    ∀ n h : ℕ,2*n≤h → ∀ θ : SpineType,
      orderedPrefixKernel h θ {p | noCrossings n h p}≤ENNReal.ofReal (q^n) := by
  classical
  intro n
  induction n with
  | zero =>
    intro h _ θ
    have he : {p : PrefixData h | noCrossings 0 h p}=univ := by
      ext p
      simp only [noCrossings,mem_ofPred_eq,IsEmpty.forall_iff,mem_univ]
    rw [he,measure_univ,pow_zero,ENNReal.ofReal_one]
  | succ n ih =>
    intro H hH θ
    obtain ⟨h,rfl⟩ : ∃ h,H=h+2 := ⟨H-2,by omega⟩
    have hlen : 2*n≤h := by omega
    rw [avoidance_block_recursion]
    have hm : Measurable (goodPairᶜ.indicator (fun _=>ENNReal.ofReal (q^n))) :=
      measurable_const.indicator measurableSet_goodPair.compl
    calc
      _ ≤ ∫⁻ s,∫⁻ t,goodPairᶜ.indicator (fun _=>ENNReal.ofReal (q^n)) (s,t)
          ∂actualStepKernel (stepType s) ∂actualStepKernel θ := by
        apply lintegral_mono
        intro s
        apply lintegral_mono
        intro t
        by_cases hg : (s,t)∈goodPair
        · simp only [ite_eq_left hg,indicator_of_notMem (show (s,t)∉goodPairᶜ from not_not.mpr hg),le_refl]
        · simp only [ite_eq_right hg,indicator_of_mem (show (s,t)∈goodPairᶜ from hg)]
          exact ih h hlen (stepType t)
      _ = ENNReal.ofReal (q^n)*pairLaw θ goodPairᶜ := by
        change (∫⁻ s,∫⁻ t,goodPairᶜ.indicator (fun _=>ENNReal.ofReal (q^n)) (s,t)
          ∂nextStepKernel s ∂actualStepKernel θ)=_
        rw [←Measure.lintegral_compProd hm,lintegral_indicator measurableSet_goodPair.compl,
          lintegral_const,Measure.restrict_apply_univ]
        rfl
      _ ≤ ENNReal.ofReal (q^n)*ENNReal.ofReal q :=
        mul_le_mul_of_nonneg_left (hbad θ) (by positivity)
      _ = _ := by rw [←ENNReal.ofReal_mul (pow_nonneg hq n),pow_succ]

end WP.V5.Brownian.SpineCut
