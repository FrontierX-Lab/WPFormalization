import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak convergence through observations with an asymptotically
negligible exceptional source event. The observations and underlying
sample types may vary with the index. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal

universe u v w z

namespace WP.Probability

/-- A source law can be read through a sequence of observations whose
sequential limit is prescribed almost surely on the original limiting
sample. The proof uses the closed tails of source points whose
observations lie in the fixed closed test set. -/
theorem probability_tendsto_of_sequential_readout_on_source
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : Type v} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type w} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n))
    (X : ∀ n, Ω n → E) (Y : ∀ n, Ω n → S)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (G : ∀ n, Set (Ω n)) (hBad : Tendsto (fun n => (P n).toMeasure ((G n)ᶜ)) atTop (𝓝 0))
    {Ωlimit : Type z} [MeasurableSpace Ωlimit]
    (Q : ProbabilityMeasure Ωlimit) (Xlimit : Ωlimit → E) (Ylimit : Ωlimit → S)
    (hXlimit : Measurable Xlimit) (hYlimit : Measurable Ylimit)
    (hWeak : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 (Q.map Xlimit)))
    (hSeq : ∀ᵐ q ∂Q.toMeasure, ∀ (k : ℕ → ℕ) (_hk : ∀ j, j ≤ k j)
        (ω : ∀ j, Ω (k j)) (_hg : ∀ j, ω j ∈ G (k j)),
      Tendsto (fun j => X (k j) (ω j)) atTop (𝓝 (Xlimit q)) →
        Tendsto (fun j => Y (k j) (ω j)) atTop (𝓝 (Ylimit q))) :
    Tendsto (fun n => (P n).map (Y n)) atTop (𝓝 (Q.map Ylimit)) := by
  classical
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  let B (j : ℕ) : Set E := {x | ∃ (n : ℕ) (_hn : j ≤ n) (ω : Ω n),
    ω ∈ G n ∧ Y n ω ∈ C ∧ X n ω = x}
  let A (j : ℕ) := closure (B j)
  have hA (j : ℕ) : IsClosed (A j) := isClosed_closure
  have hMono : Antitone A := by
    intro i j hij
    apply closure_mono
    rintro x ⟨n,hn,ω,hω,hYω,hXω⟩
    exact ⟨n,hij.trans hn,ω,hω,hYω,hXω⟩
  have hIncl : ∀ᵐ q ∂Q.toMeasure, q ∈ Xlimit ⁻¹' (⋂ j, A j) → q ∈ Ylimit ⁻¹' C := by
    filter_upwards [hSeq] with q hq hx
    let x := Xlimit q
    have hx' : x ∈ ⋂ j, A j := hx
    have hNear (j : ℕ) :
        ∃ (n : ℕ) (_hn : j ≤ n) (ω : Ω n), ω ∈ G n ∧
          Y n ω ∈ C ∧ dist x (X n ω) < 1/((j:ℝ)+1) := by
      obtain ⟨b,⟨n,hn,ω,hω,hYω,rfl⟩,hDis⟩ :=
        Metric.mem_closure_iff.mp (mem_iInter.mp hx' j) (1/((j:ℝ)+1)) (by positivity)
      exact ⟨n,hn,ω,hω,hYω,hDis⟩
    choose k hk ω hGood hYC hDis using hNear
    have hXLim : Tendsto (fun j => X (k j) (ω j)) atTop (𝓝 x) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [dist_comm]
      exact (hDis j).le
    exact hC.mem_of_tendsto (hq k hk ω hGood hXLim) (Eventually.of_forall hYC)
  have hL (j : ℕ) : limsup (fun n => ((P n).map (Y n)).toMeasure C) atTop ≤ (Q.map Xlimit).toMeasure (A j) := by
    have hSet {n : ℕ} (hn : j ≤ n) : (Y n) ⁻¹' C ⊆ (G n)ᶜ ∪ (X n) ⁻¹' (A j) := by
      intro ω hω
      by_cases h : ω ∈ G n
      · exact Or.inr (subset_closure ⟨n,hn,ω,h,hω,rfl⟩)
      · exact Or.inl h
    have hUpper : ∀ᶠ n in atTop, ((P n).map (Y n)).toMeasure C ≤
        (P n).toMeasure ((G n)ᶜ) + ((P n).map (X n)).toMeasure (A j) := by
      filter_upwards [eventually_ge_atTop j] with n hn
      rw [ProbabilityMeasure.map_apply' _ (hY n).aemeasurable hC.measurableSet,
        ProbabilityMeasure.map_apply' _ (hX n).aemeasurable (hA j).measurableSet]
      exact (measure_mono (hSet hn)).trans (measure_union_le _ _)
    calc
      _ ≤ limsup (fun n => (P n).toMeasure (G n)ᶜ + ((P n).map (X n)).toMeasure (A j)) atTop :=
        limsup_le_limsup hUpper
      _ = limsup (fun n => ((P n).map (X n)).toMeasure (A j)) atTop :=
        ENNReal.limsup_add_of_left_tendsto_zero hBad _
      _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak (hA j)
  have hAbove := tendsto_measure_iInter_atTop (μ := (Q.map Xlimit).toMeasure)
    (fun j => (hA j).measurableSet.nullMeasurableSet) hMono ⟨0,measure_ne_top _ _⟩
  have hInter := le_of_tendsto_of_tendsto' tendsto_const_nhds hAbove hL
  change limsup (fun n => ((P n).map (Y n)).toMeasure C) atTop ≤ (Q.map Ylimit).toMeasure C
  refine hInter.trans ?_
  rw [ProbabilityMeasure.map_apply' _ hXlimit.aemeasurable
    (MeasurableSet.iInter (fun j => (hA j).measurableSet)),
    ProbabilityMeasure.map_apply' _ hYlimit.aemeasurable hC.measurableSet]
  exact measure_mono_ae hIncl

/-- If every convergent source subsequence outside the exceptional events
has the prescribed observation limit, its weak law has the same limit.
The proof uses the closed tails of source points whose observations lie
in a fixed closed test set. -/
theorem probability_tendsto_of_sequential_readout
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : Type v} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type w} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n))
    (X : ∀ n, Ω n → E) (Y : ∀ n, Ω n → S)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (G : ∀ n, Set (Ω n)) (hBad : Tendsto (fun n => (P n).toMeasure ((G n)ᶜ)) atTop (𝓝 0))
    (Q : ProbabilityMeasure E) (f : E → S) (hf : Measurable f)
    (hWeak : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 Q))
    (hSeq : ∀ (k : ℕ → ℕ) (_hk : ∀ j, j ≤ k j) (ω : ∀ j, Ω (k j))
        (_hg : ∀ j, ω j ∈ G (k j)) (x : E),
      Tendsto (fun j => X (k j) (ω j)) atTop (𝓝 x) →
        Tendsto (fun j => Y (k j) (ω j)) atTop (𝓝 (f x))) :
    Tendsto (fun n => (P n).map (Y n)) atTop (𝓝 (Q.map f)) := by
  have hId : Q.map id = Q := by
    apply Subtype.ext
    exact Measure.map_id
  have hWeak' : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 (Q.map id)) := hId.symm ▸ hWeak
  apply probability_tendsto_of_sequential_readout_on_source P X Y hX hY G hBad
    Q id f measurable_id hf hWeak'
  exact ae_of_all _ (fun x k hk ω hg hlim => hSeq k hk ω hg x hlim)

end WP.Probability
