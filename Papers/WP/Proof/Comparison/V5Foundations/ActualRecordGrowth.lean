import Papers.WP.Proof.Comparison.MaximaRecursion
import Papers.WP.Proof.Comparison.TerminalWeighted
import Papers.WP.Proof.Statements.Weighted
import Papers.WP.Proof.Comparison.RecordGrowth
import Papers.WP.Proof.Comparison.MaximaRates
noncomputable section
namespace WP.V5.FoundationsRecordProof
open Set Filter
open scoped Topology
theorem actual_clipped_maximum_subexponential (P : PsiTheory) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc (0:ℝ) c₀, ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ,
        clippedComplexityMaximum P c h ≤ C*Real.exp (ε*h) := by
  obtain ⟨cL,hcL,hlinearFamily⟩:=weighted_linear_bound
  obtain ⟨cS,hcS,hseparatingFamily⟩:=weighted_separating_bound
  refine ⟨min cL cS,lt_min hcL hcS,?_⟩
  intro c hc
  have hcLin:c∈Ioc 0 cL:=⟨hc.1,hc.2.trans (min_le_left _ _)⟩
  have hcSep:c∈Ioc 0 cS:=⟨hc.1,hc.2.trans (min_le_right _ _)⟩
  obtain ⟨L₁,L,hL₁,hL,hlinear⟩:=hlinearFamily c hcLin
  obtain ⟨B₁,B,hB₁,hB,hseparating⟩:=hseparatingFamily c hcSep
  obtain ⟨K,hK,hterminal⟩:=terminal_weighted_ratio_bounded P c hc.1
  have hl:∀g pivot:ℕ,∀d:List ℕ,PivotChoice pivot d→¬Terminal g (pivot::d)→
      (pivot::d).sum ≤ dimension g (d.length+1)→∀Y∈Icc (0:ℝ) y₀,
      weightedLinear c Y g pivot d ≤ 1+L/Real.sqrt (complexity g (d.length+1)):=by
    intro g pivot d hp ht hd Y hY
    exact (hlinear g pivot d hp ht hd Y hY).1.trans (hlinear g pivot d hp ht hd Y hY).2
  have hs:∀g pivot:ℕ,∀d:List ℕ,PivotChoice pivot d→¬Terminal g (pivot::d)→
      (pivot::d).sum ≤ dimension g (d.length+1)→∀Y∈Icc (0:ℝ) y₀,
      weightedSeparating c Y g pivot d ≤ B/Real.sqrt (complexity g (d.length+1)):=by
    intro g pivot d hp ht hd Y hY
    exact (hseparating g pivot d hp ht hd Y hY).1.trans (hseparating g pivot d hp ht hd Y hY).2
  let f:=clippedComplexityMaximum P c
  have hreduce:∀a b:ℝ,0<b→b<a→a-b<(1/12:ℝ)→
      a∈Analysis.exponentialRates f→b∈Analysis.exponentialRates f:=by
    intro a b hb hba hab ha
    obtain ⟨Ca,hCa,hglobal⟩:=ha.2
    obtain ⟨Cb,hCb,hbound⟩:=Analysis.exponential_bound_of_record_recursion f b L (Ca*B) K hb (by
      intro n hn hrec
      exact Comparison.exponential_record_recurrence P c L B K a b Ca hb hab.le hCa.le hK.le
        hglobal hterminal hl hs n hn hrec)
    exact ⟨hb.le,Cb,hCb,hbound⟩
  exact Analysis.subexponential_of_rate_reduction f (1/12) (by norm_num)
    (clippedComplexityMaximum_rates_nonempty P c) hreduce

lemma log_rate_eventually_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n, f n ≤ C*Real.exp (ε*n))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (f n)/(n:ℝ) ≤ ε := by
  obtain ⟨C,hC,hbound⟩ := hs (ε/2) (half_pos hε)
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => Real.log C/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul (Real.log C)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds (half_pos hε))] with n hn hsmall
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases hz : f n=0
  · rw [hz,Real.log_zero,zero_div]
    exact hε.le
  · have hp := (hf n).lt_of_ne' hz
    have hl := Real.log_le_log hp (hbound n)
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
    have hd := div_le_div_of_nonneg_right hl hnp.le
    have he : (Real.log C+ε/2*(n:ℝ))/(n:ℝ)=Real.log C/(n:ℝ)+ε/2 := by field_simp
    rw [he] at hd
    linarith

lemma real_log_limsup_nonpos_of_subexponential (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n, f n ≤ C*Real.exp (ε*n)) :
    Filter.limsup (fun n => Real.log (f n)/(n:ℝ)) atTop ≤ 0 := by
  let u : ℕ → ℝ := fun n => Real.log (f n)/(n:ℝ)
  by_cases hc : atTop.IsCoboundedUnder (· ≤ ·) u
  · apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [zero_add] using Filter.limsup_le_of_le hc (log_rate_eventually_le f hf hs ε hε)
  · change sInf {a : ℝ | ∀ᶠ n : ℕ in atTop, u n ≤ a} ≤ 0
    have hn : ¬ BddBelow {a : ℝ | ∀ᶠ n : ℕ in atTop, u n ≤ a} := hc
    rw [csInf_of_not_bddBelow hn]
    simp

theorem no_exponential_record_growth_proved (P : PsiTheory) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
      Filter.limsup (fun h : ℕ => Real.log (clippedComplexityMaximum P c h)/(h:ℝ))
        atTop ≤ 0 := by
  obtain ⟨c₀,hc₀,hsub⟩ := actual_clipped_maximum_subexponential P
  exact ⟨c₀,hc₀,fun c hc => real_log_limsup_nonpos_of_subexponential _
    (clippedComplexityMaximum_nonneg P c) (hsub c hc)⟩

end WP.V5.FoundationsRecordProof
