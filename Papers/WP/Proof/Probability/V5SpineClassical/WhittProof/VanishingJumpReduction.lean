import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.BoundedIncrementReduction

/-! An asymptotically bounded-jump approximation on every original row space. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology

private lemma leftTail_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hpos : ∀ ω, 0 ≤ f ω) (t : ℝ) (ht : 0 < t) :
    μ.real {ω | t < f ω} ≤ (∫ ω,f ω ∂μ)/t := by
  have h := (hf.div_const t).measure_le_integral
    (Eventually.of_forall fun ω => div_nonneg (hpos ω) ht.le)
    (fun ω hω => (le_div_iff₀ ht).mpr (by simpa only [one_mul] using (show t < f ω from hω).le))
  rw [integral_div] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (integral_nonneg hpos) ht.le))

/-- Approximate each row on its own space at a cutoff for which both the
large-jump event and the conditional-centering error vanish in probability. -/
theorem exists_bounded_row_approximation {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (M : (n : ℕ) → ℕ → Ω n → ℝ) (hM : ∀ n, Martingale (M n) (F n) (μ n))
    (N : ℕ → ℕ) (h₀ : ∀ n ω, M n 0 ω = 0)
    (J : (n : ℕ) → Ω n → ℝ) (hJ : ∀ n, Integrable (J n) (μ n)) (hJ₀ : ∀ n ω, 0 ≤ J n ω)
    (hD : ∀ n i, i < N n → ∀ ω, |rowIncrement (M n) i ω| ≤ J n ω)
    (hJlim : Tendsto (fun n => ∫ ω,J n ω ∂μ n) atTop (𝓝 0)) :
    ∃ (r : ℕ → ℝ) (Y : (n : ℕ) → ℕ → Ω n → ℝ) (E : (n : ℕ) → Ω n → ℝ),
      Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 < r n) ∧ (∀ n, Martingale (Y n) (F n) (μ n)) ∧
      (∀ n ω, Y n 0 ω = 0) ∧ (∀ n i ω, |rowIncrement (Y n) i ω| ≤ 2*r n) ∧
      (∀ n, Integrable (E n) (μ n)) ∧ (∀ n ω, 0 ≤ E n ω) ∧
      (∀ n ω, J n ω ≤ r n → ∀ k ≤ N n,
        |Y n k ω-M n k ω| ≤ E n ω ∧
          |rowOptionalBracket (Y n) k ω-rowOptionalBracket (M n) k ω| ≤ 3*r n*E n ω) ∧
      Tendsto (fun n => (μ n).real {ω | r n < J n ω}) atTop (𝓝 0) ∧
      (∀ δ > 0, Tendsto (fun n => (μ n).real {ω | δ < E n ω}) atTop (𝓝 0)) := by
  classical
  let m (n : ℕ) := ∫ ω,J n ω ∂μ n
  have hm (n : ℕ) : 0 ≤ m n := integral_nonneg (hJ₀ n)
  let r (n : ℕ) := Real.sqrt (m n)+1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hSqrt : Tendsto (fun n => Real.sqrt (m n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hJlim
  have hInv : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  have hr₀ : Tendsto r atTop (𝓝 0) := by simpa only [r,add_zero] using hSqrt.add hInv
  choose Y E hYM hY₀ hYjump hE₀ hEint hEmean hErr using
    fun n => bounded_increment_martingale_approximation (hM n) (N n) (h₀ n)
      (r n) (hr n).le (J n) (hJ n) (hJ₀ n) (hD n)
  let A (n : ℕ) : Set (Ω n) := {ω | r n < J n ω}
  let B (δ : ℝ) (n : ℕ) : Set (Ω n) := {ω | δ < E n ω}
  have hA : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hSqrt
    apply Eventually.of_forall
    intro n
    apply (leftTail_markov (hJ n) (hJ₀ n) (r n) (hr n)).trans
    apply (div_le_iff₀ (hr n)).mpr
    change m n ≤ Real.sqrt (m n)*r n
    calc
      m n = Real.sqrt (m n)*Real.sqrt (m n) := by rw [← pow_two,Real.sq_sqrt (hm n)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  have hB (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n => (μ n).real (B δ n)) atTop (𝓝 0) := by
    have h := hJlim.div_const δ
    rw [zero_div] at h
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ h
    apply Eventually.of_forall
    intro n
    exact (leftTail_markov (hEint n) (hE₀ n) δ hδ).trans
      (div_le_div_of_nonneg_right (hEmean n) hδ.le)
  exact ⟨r,Y,E,hr₀,hr,hYM,hY₀,hYjump,hEint,hE₀,hErr,hA,hB⟩

end WP.Probability.SpineClassical
