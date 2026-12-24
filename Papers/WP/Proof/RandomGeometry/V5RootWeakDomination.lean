import Papers.WP.Proof.RandomGeometry.V5RootMeasureTransfer
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The limiting form of (N.5), with actual weak convergence of
probability measures and approximation of compact indicators. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace WP.V5.RootMeasure
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology BoundedContinuousFunction

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private def closedApprox (F : Set Ω) (n : ℕ) : Ω →ᵇ NNReal := by
  let f (x : Ω) := max 0 (1-(n:ℝ)*infDist x F)
  have hLo : ∀x, 0 ≤ f x := fun _ => le_max_left _ _
  have hHi : ∀x, f x ≤ 1 := fun _ =>
    max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg))
  have hF : Continuous f := continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_infDist_pt F)))
  apply BoundedContinuousFunction.mkOfBound ⟨fun x => ⟨f x,hLo x⟩,hF.subtype_mk hLo⟩ 1
  intro x y
  change dist (f x) (f y) ≤ 1
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hLo x,hLo y,hHi x,hHi y]

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem closedApprox_le_one (F : Set Ω) (n : ℕ) (x : Ω) : closedApprox F n x ≤ 1 := by
  change max 0 (1-(n:ℝ)*infDist x F) ≤ 1
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg))

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem closedApprox_tendsto_ind (F : Set Ω) (hF : IsClosed F) (hn : F.Nonempty) (x : Ω) :
    Tendsto (fun n : ℕ => (closedApprox F n x : ℝ≥0∞)) atTop
      (𝓝 (F.indicator (fun _ => (1:ℝ≥0∞)) x)) := by
  by_cases hx : x ∈ F
  · rw [indicator_of_mem hx]
    have hconst (n : ℕ) : closedApprox F n x = 1 := by
      apply Subtype.ext
      change max 0 (1-(n:ℝ)*infDist x F)=1
      rw [infDist_zero_of_mem hx,mul_zero,sub_zero,max_eq_right zero_le_one]
    simpa only [hconst,ENNReal.coe_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 1))
  · rw [indicator_of_notMem hx]
    have hd : 0 < infDist x F := (hF.notMem_iff_infDist_pos hn).mp hx
    obtain ⟨N,hN⟩ := exists_nat_ge (1/infDist x F)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : 1 ≤ (n:ℝ)*infDist x F := (div_le_iff₀ hd).mp
      (hN.trans (by exact_mod_cast hn))
    have hEq : closedApprox F n x = 0 := by
      apply Subtype.ext
      change max 0 (1-(n:ℝ)*infDist x F)=0
      exact max_eq_left (sub_nonpos.mpr hz)
    rw [hEq,ENNReal.coe_zero]

private theorem closedApprox_lintegral (μ : Measure Ω) [IsFiniteMeasure μ] (F : Set Ω)
    (hF : IsClosed F) (hNe : F.Nonempty) :
    Tendsto (fun n : ℕ => ∫⁻ x, (closedApprox F n x : ℝ≥0∞) ∂μ) atTop (𝓝 (μ F)) := by
  have hFin : (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂μ) ≠ ∞ := by
    rw [lintegral_const,one_mul]
    exact measure_ne_top _ _
  have hLim := tendsto_lintegral_filter_of_dominated_convergence (μ:=μ) (fun _ => (1:ℝ≥0∞))
    (Eventually.of_forall fun n => (ENNReal.continuous_coe.comp (closedApprox F n).continuous).measurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => by
      change (closedApprox F n x : ℝ≥0∞) ≤ 1
      exact_mod_cast closedApprox_le_one F n x)
    hFin (Eventually.of_forall (closedApprox_tendsto_ind F hF hNe))
  rwa [lintegral_indicator hF.measurableSet,lintegral_const,one_mul,Measure.restrict_apply_univ] at hLim

/-- Uniform continuous-test domination with an error tending to zero
passes through simultaneous weak limits and gives absolute continuity
on the Borel sets of the common actual root-state space. -/
theorem absolute_continuity_of_weak_limit_domination
    (ξ ζ : ℕ → ProbabilityMeasure Ω) (ν μ : ProbabilityMeasure Ω)
    (hξ : Tendsto ξ atTop (𝓝 ν)) (hζ : Tendsto ζ atTop (𝓝 μ))
    (hdom : ∀ ε : NNReal, 0 < ε → ∃ B : NNReal, ∀ f : Ω →ᵇ NNReal,
      (∀ x,f x ≤ 1) → ∀ᶠ n in atTop,
        (∫⁻ x, (f x : ℝ≥0∞) ∂(ξ n : Measure Ω)) ≤
          (B:ℝ≥0∞)*(∫⁻ x, (f x : ℝ≥0∞) ∂(ζ n : Measure Ω))+(ε:ℝ≥0∞)) :
    (ν : Measure Ω) ≪ (μ : Measure Ω) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hμ
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨B,hB⟩ := hdom ε hε
  have hLim (f : Ω →ᵇ NNReal) (hf : ∀x,f x ≤ 1) :
      (∫⁻ x, (f x:ℝ≥0∞) ∂(ν : Measure Ω)) ≤
        (B:ℝ≥0∞)*(∫⁻ x, (f x:ℝ≥0∞) ∂(μ : Measure Ω))+(ε:ℝ≥0∞) := by
    have h1 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hξ f
    have h2 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hζ f
    exact le_of_tendsto_of_tendsto h1 ((ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.coe_ne_top : (B:ℝ≥0∞) ≠ ⊤))).add tendsto_const_nhds)
      (hB f hf)
  by_contra! hFail
  change 0+(ε:ℝ≥0∞) < (ν:Measure Ω) s at hFail
  rw [zero_add] at hFail
  obtain ⟨F,hFs,hF,hνF⟩ := hs.exists_lt_isClosed_of_ne_top (measure_ne_top (ν : Measure Ω) s) hFail
  have hNe : F.Nonempty := by
    by_contra! h
    rw [h,measure_empty] at hνF
    exact (not_lt_of_ge bot_le) hνF
  have hμF : (μ : Measure Ω) F = 0 := le_antisymm ((measure_mono hFs).trans_eq hμ) bot_le
  have h1 := closedApprox_lintegral (ν : Measure Ω) F hF hNe
  have h2 := closedApprox_lintegral (μ : Measure Ω) F hF hNe
  have hx := le_of_tendsto_of_tendsto' h1
    ((ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.coe_ne_top : (B:ℝ≥0∞) ≠ ⊤))).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (ε:ℝ≥0∞)) atTop (𝓝 (ε:ℝ≥0∞))))
    (fun n => hLim _ (closedApprox_le_one F n))
  rw [hμF,mul_zero,zero_add] at hx
  exact (not_lt_of_ge hx) hνF

end WP.V5.RootMeasure
