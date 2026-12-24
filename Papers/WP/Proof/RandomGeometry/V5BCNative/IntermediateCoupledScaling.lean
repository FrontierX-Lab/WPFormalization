import Papers.WP.Proof.Geometry.MeasuredScaling.CompactTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereCommonCostLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal Topology

namespace WP.V5.Brownian

/-- The finite Y.13 comparison can be transported through the same two
varying units on both carriers. The second scale error converges in
probability on the fixed comparison code law itself. -/
theorem compact_ghp_law_of_coupled_rescaling
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Θ : Type*} [MeasurableSpace Θ]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ProbabilityMeasure Θ) (C : Θ → CompactGHP) (hC : Measurable C)
    (code : ∀ n, Ω n → Θ) (hCode : ∀ n, Measurable (code n))
    (hSource : ∀ n, (P n).map (code n) = S.toMeasure)
    (X : ∀ n, Ω n → CompactGHP) (hX : ∀ n, Measurable (X n))
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (b : ℕ → ℝ≥0)
    (d : ℝ) (hd : 0 < d) (c : ℝ≥0)
    (hA : Tendsto a atTop (𝓝 d)) (hB : Tendsto b atTop (𝓝 c)) :
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    let Xₙ n := compactGHPRescale (a n) (ha n) (b n) ∘ X n
    let hXₙ n : Measurable (Xₙ n) :=
      (compact_ghp_rescale_lipschitz (a n) (ha n) (b n)).continuous.measurable.comp (hX n)
    let Cfinal := compactGHPRescale d hd c ∘ C
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < dist (X n w) (C (code n w))}) atTop (𝓝 0)) →
      let U (n : ℕ) : ProbabilityMeasure CompactGHP :=
        ⟨(P n).map (Xₙ n), (Measure.isProbabilityMeasure_map_iff (hXₙ n).aemeasurable).mpr inferInstance⟩
      Tendsto U atTop (𝓝 (S.map Cfinal)) := by
  intro instMetric Xₙ hXₙ Cfinal hDist U
  let _ : MetricSpace CompactGHP := instMetric
  let Cₙ n := compactGHPRescale (a n) (ha n) (b n) ∘ C
  have hCfinal : Measurable Cfinal := (compact_ghp_rescale_lipschitz d hd c).continuous.measurable.comp hC
  have hEdist n : Measurable (fun p => edist (Cₙ n p) (Cfinal p)) := by
    let error (x : CompactGHP) :=
      edist (compactGHPRescale (a n) (ha n) (b n) x) (compactGHPRescale d hd c x)
    have hError : Continuous error :=
      (compact_ghp_rescale_lipschitz (a n) (ha n) (b n)).continuous.edist
        (compact_ghp_rescale_lipschitz d hd c).continuous
    exact hError.measurable.comp hC
  have hCodeDist : TendstoInMeasure S.toMeasure Cₙ atTop Cfinal := by
    apply tendstoInMeasure_of_tendsto_ae_of_measurable_edist hEdist
    exact Eventually.of_forall fun p =>
      (compact_ghp_rescale_tendsto atTop (fun _ => C p) (C p) a ha b d hd c hA hB) tendsto_const_nhds
  have hVar (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => P n {w | ε < dist (Cₙ n (code n w)) (Cfinal (code n w))}) atTop (𝓝 0) := by
    have hFixed := hCodeDist (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFixed (fun _ => bot_le)
    intro n
    let E := {p | ENNReal.ofReal ε ≤ edist (Cₙ n p) (Cfinal p)}
    have hE : MeasurableSet E := measurableSet_le measurable_const (hEdist n)
    change _ ≤ S.toMeasure E
    rw [← hSource n, Measure.map_apply (hCode n) hE]
    apply measure_mono
    intro w hw
    change ENNReal.ofReal ε ≤ edist (Cₙ n (code n w)) (Cfinal (code n w))
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hw.le
  have hComparison n : Measurable (Cfinal ∘ code n) := hCfinal.comp (hCode n)
  have hMarginal n : (P n).map (Cfinal ∘ code n) = (S.map Cfinal).toMeasure := by
    rw [← Measure.map_map hCfinal (hCode n), hSource n, ProbabilityMeasure.toMeasure_map]
  apply compact_ghp_law_of_coupled_dist P Xₙ (fun n => Cfinal ∘ code n) hXₙ hComparison
    (S.map Cfinal) hMarginal
  intro ε hε
  let K := max d (c : ℝ) + 1
  have hK : 0 < K := by dsimp [K]; linarith [le_max_left d (c : ℝ)]
  have hMax := hA.max (NNReal.continuous_coe.continuousAt.tendsto.comp hB)
  have hBound : ∀ᶠ n in atTop, max (a n) (b n : ℝ) ≤ K :=
    (hMax.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h
  let η := ε / 2 / K
  have hη : 0 < η := div_pos (half_pos hε) hK
  have hUpper := (hDist η hη).add (hVar (ε / 2) (half_pos hε))
  simp only [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hBound] with n hn
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro w hw
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
  have hSame : dist (Xₙ n w) (Cₙ n (code n w)) ≤
      max (a n) (b n : ℝ) * dist (X n w) (C (code n w)) := by
    have hv := (compact_ghp_rescale_lipschitz (a n) (ha n) (b n)).dist_le_mul (X n w) (C (code n w))
    simpa only [Xₙ, Cₙ, Function.comp_apply, NNReal.coe_max, Real.coe_toNNReal _ (ha n).le] using hv
  have hFinal : dist (Xₙ n w) (Cfinal (code n w)) ≤ ε := calc
    _ ≤ dist (Xₙ n w) (Cₙ n (code n w)) + dist (Cₙ n (code n w)) (Cfinal (code n w)) :=
      dist_triangle _ _ _
    _ ≤ K * η + ε / 2 := add_le_add (hSame.trans (mul_le_mul hn h.1 dist_nonneg hK.le)) h.2
    _ = _ := by dsimp [η]; field_simp; ring
  exact (not_lt_of_ge hFinal) hw

end WP.V5.Brownian
