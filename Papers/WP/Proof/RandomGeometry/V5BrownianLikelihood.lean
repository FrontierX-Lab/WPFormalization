import Papers.WP.Proof.RandomGeometry.V5BrownianPrefixEstimates
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace WP.V5.BrownianPrefix

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- The exceptional terminal types in Appendix S. No uniform coefficient asymptotic
is assumed: the union takes the entire tail of the pointwise coefficient sequence. -/
def tailBad (b : ℕ → Θ → ℝ) (η : ℝ) (N : ℕ) : Set Θ :=
  {θ | ∃ k, N ≤ k ∧ η < |b k θ - 1|}

omit [MeasurableSpace Θ] in
theorem tailBad_antitone (b : ℕ → Θ → ℝ) (η : ℝ) :
    Antitone (tailBad b η) := by
  intro N M hNM θ hθ
  obtain ⟨k, hk, hbad⟩ := hθ
  exact ⟨k, hNM.trans hk, hbad⟩

theorem tailBad_measurable (b : ℕ → Θ → ℝ) (hb : ∀ k, Measurable (b k))
    (η : ℝ) (N : ℕ) : MeasurableSet (tailBad b η N) := by
  have heq : tailBad b η N = ⋃ k ≥ N, {θ | η < |b k θ - 1|} := by
    ext θ
    simp only [tailBad, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_lt measurable_const (by fun_prop)

omit [MeasurableSpace Θ] in
theorem tailBad_iInter (b : ℕ → Θ → ℝ)
    (hb : ∀ θ, Tendsto (fun k ↦ b k θ) atTop (𝓝 1))
    (η : ℝ) (hη : 0 < η) : (⋂ N, tailBad b η N) = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro θ hθ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hb θ) η hη
  obtain ⟨k, hk, hbad⟩ := mem_iInter.1 hθ N
  have hgood := hN k hk
  rw [Real.dist_eq] at hgood
  exact (not_lt_of_ge hgood.le) hbad

/-- Pointwise coefficient asymptotics suffice under a finite stationary type law. -/
theorem tailBad_measure_tendsto_zero (ν : Measure Θ) [IsFiniteMeasure ν]
    (b : ℕ → Θ → ℝ) (hbmeas : ∀ k, Measurable (b k))
    (hb : ∀ θ, Tendsto (fun k ↦ b k θ) atTop (𝓝 1))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun N ↦ ν.real (tailBad b η N)) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := ν)
    (fun N ↦ (tailBad_measurable b hbmeas η N).nullMeasurableSet)
    (tailBad_antitone b η) ⟨0, measure_ne_top _ _⟩
  rw [tailBad_iInter b hb η hη, measure_empty] at hlim
  simpa only [Measure.real, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal (by simp)).comp hlim

/-- The minimum-density estimate used for the exact prefix/root likelihoods.
The exceptional event can depend arbitrarily on both mass and terminal type. -/
theorem overlap_deficit_le_bad (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) (hRnonneg : ∀ ω, 0 ≤ R ω)
    (bad : Set Ω) (hbad : MeasurableSet bad) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hlower : ∀ ω ∉ bad, c ≤ R ω) :
    1 - (∫ ω, min 1 (R ω) ∂μ) ≤ μ.real bad + (1 - c) := by
  have hmin0 : ∀ ω, 0 ≤ min 1 (R ω) := fun ω ↦ le_min (by norm_num) (hRnonneg ω)
  have hminint : Integrable (fun ω ↦ min 1 (R ω)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      ((measurable_const.min hR).aestronglyMeasurable)
    exact ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hmin0 ω)]
      exact min_le_left _ _
  have hlow : badᶜ.indicator (fun _ : Ω ↦ c) ≤ fun ω ↦ min 1 (R ω) := by
    intro ω
    by_cases hω : ω ∈ bad
    · have hm : ω ∉ badᶜ := by simpa only [mem_compl_iff, not_not] using hω
      rw [Set.indicator_of_notMem hm]
      exact hmin0 ω
    · rw [indicator_of_mem (show ω ∈ badᶜ from hω)]
      exact le_min hc1 (hlower ω hω)
  have hint := integral_mono ((integrable_const c).indicator hbad.compl) hminint hlow
  rw [integral_indicator_const c hbad.compl, smul_eq_mul] at hint
  have hcompl := measureReal_add_measureReal_compl (μ := μ) hbad
  simp only [probReal_univ] at hcompl
  have hbad0 : 0 ≤ μ.real bad := measureReal_nonneg
  nlinarith

/-- The root-decoration minimum-density argument: no dominating bound for the
untruncated density is required, because its overlap with one is bounded. -/
theorem overlap_tendsto_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : ℕ → Ω → ℝ) (hRmeas : ∀ n, Measurable (R n))
    (hRnonneg : ∀ n ω, 0 ≤ R n ω)
    (hRlim : ∀ ω, Tendsto (fun n ↦ R n ω) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ ω, min 1 (R n ω) ∂μ) atTop (𝓝 1) := by
  have hlim : ∀ ω, Tendsto (fun n ↦ min 1 (R n ω)) atTop (𝓝 1) := by
    intro ω
    simpa only [min_self] using (tendsto_const_nhds (x := (1 : ℝ))).min (hRlim ω)
  have hdom : ∀ n, ∀ᵐ ω ∂μ, ‖min 1 (R n ω)‖ ≤ (1 : ℝ) := by
    intro n
    exact ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (hRnonneg n ω))]
      exact min_le_left _ _
  have ht := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    (fun n ↦ (measurable_const.min (hRmeas n)).aestronglyMeasurable)
    (integrable_const 1) hdom (ae_of_all μ hlim)
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using ht

/-- The varying terminal law can be dependent on all omitted-mass variables.
Only its eventwise total-variation bound to the stationary law is used here. -/
theorem terminal_bad_tendsto_zero (ν : Measure Θ) [IsFiniteMeasure ν]
    (laws : ℕ → Measure Θ) (b : ℕ → Θ → ℝ) (hbmeas : ∀ k, Measurable (b k))
    (hb : ∀ θ, Tendsto (fun k ↦ b k θ) atTop (𝓝 1))
    (η : ℝ) (hη : 0 < η) (errors : ℕ → ℝ)
    (herrors : Tendsto errors atTop (𝓝 0))
    (hcompare : ∀ N s, MeasurableSet s → |(laws N).real s - ν.real s| ≤ errors N) :
    Tendsto (fun N ↦ (laws N).real (tailBad b η N)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun N ↦ sub_le_iff_le_add.mp ((le_abs_self _).trans
      (hcompare N _ (tailBad_measurable b hbmeas η N))))
  simpa only [zero_add] using herrors.add
    (tailBad_measure_tendsto_zero ν b hbmeas hb η hη)

/-- The uniform mark changes the asymptotic size factor to an inverse square root,
which is at least one. This is the lower bound used in the prefix likelihood proof. -/
theorem normalized_likelihood_lower (N M a d η : ℝ)
    (hN : 0 < N) (hM0 : 0 ≤ M) (hMN : M < N)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (ha : |a - 1| ≤ η) (hd : |d - 1| ≤ η) :
    (1 - η) / (1 + η) ≤ Real.sqrt (N / (N - M)) * (a / d) := by
  have ha0 : 0 ≤ a := by have := (abs_le.mp ha).1; linarith
  have hd0 : 0 < d := by have := (abs_le.mp hd).1; linarith
  have hdp : d ≤ 1 + η := by have := (abs_le.mp hd).2; linarith
  have hap : 1 - η ≤ a := by have := (abs_le.mp ha).1; linarith
  have hr : (1 - η) / (1 + η) ≤ a / d := by
    apply (div_le_div_iff₀ (by linarith : 0 < 1 + η) hd0).2
    exact (mul_le_mul_of_nonneg_left hdp (by linarith : 0 ≤ 1 - η)).trans
      (mul_le_mul_of_nonneg_right hap (by linarith : 0 ≤ 1 + η))
  have hfrac : 1 ≤ N / (N - M) := by
    apply (le_div_iff₀ (sub_pos.mpr hMN)).2
    linarith
  have hsqrt0 := Real.sqrt_nonneg (N / (N - M))
  have hsqr := Real.sq_sqrt (show 0 ≤ N / (N - M) by positivity)
  have hsqrt : 1 ≤ Real.sqrt (N / (N - M)) := by nlinarith
  exact hr.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hsqrt (div_nonneg ha0 hd0.le))

end WP.V5.BrownianPrefix
