import Papers.WP.Proof.Spectral.Cheeger.RelaxedCheeger

/-! The centered L¹ slope inequality passes to the original relaxed
perimeter and Cheeger infimum on a finite metric measure space. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.RelaxedCheeger

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The least L¹ deviation of a function from a constant. -/
def centeredL1Mass (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  ⨅ c : ℝ, ∫⁻ x, ‖f x - c‖ₑ ∂μ

omit [MetricSpace X] [BorelSpace X] in
/-- A set with at most half the total area is no larger than its complement. -/
theorem measure_le_compl_of_le_half (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) (hhalf : μ A ≤ μ univ / 2) :
    μ A ≤ μ Aᶜ := by
  have htotal := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) hA)
  rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ)] at htotal
  have hreal := ENNReal.toReal_mono (ENNReal.div_ne_top (measure_ne_top μ univ) (by norm_num)) hhalf
  rw [ENNReal.toReal_div, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hreal
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top μ Aᶜ)).mp
    (by linarith only [htotal, hreal])

omit [MetricSpace X] [BorelSpace X] in
private theorem measure_le_indicator_deviation (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) (hhalf : μ A ≤ μ univ / 2) (c : ℝ) :
    μ A ≤ ∫⁻ x, ‖A.indicator (fun _ => (1 : ℝ)) x - c‖ₑ ∂μ := by
  let I : X → ℝ := A.indicator (fun _ => 1)
  have hcomp := measure_le_compl_of_le_half μ hA hhalf
  have hleft : (∫⁻ x in A, ‖I x - c‖ₑ ∂μ) = ‖1 - c‖ₑ * μ A := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    simp [I, hx]
  have hright : (∫⁻ x in Aᶜ, ‖I x - c‖ₑ ∂μ) = ‖c‖ₑ * μ Aᶜ := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hA.compl] with x hx
    simp [I, show x ∉ A from hx]
  have hc : (1 : ℝ≥0∞) ≤ ‖1 - c‖ₑ + ‖c‖ₑ := by
    simpa using (enorm_add_le (1 - c) c)
  rw [← lintegral_add_compl (fun x => ‖I x - c‖ₑ) hA, hleft, hright]
  calc
    _ = 1 * μ A := (one_mul _).symm
    _ ≤ (‖1 - c‖ₑ + ‖c‖ₑ) * μ A := mul_le_mul_of_nonneg_right hc bot_le
    _ ≤ ‖1 - c‖ₑ * μ A + ‖c‖ₑ * μ Aᶜ := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcomp bot_le)

omit [MetricSpace X] [BorelSpace X] in
/-- Deviation from constants bounds the area of an admissible indicator,
with exactly the L¹ error of the approximation. -/
theorem measure_sub_indicator_error_le_centeredL1Mass
    (μ : Measure X) [IsFiniteMeasure μ] {A : Set X}
    (hA : MeasurableSet A) (hhalf : μ A ≤ μ univ / 2)
    {f : X → ℝ} (hf : Measurable f) :
    μ A - (∫⁻ x, ‖f x - A.indicator (fun _ => (1 : ℝ)) x‖ₑ ∂μ) ≤
      centeredL1Mass μ f := by
  apply le_iInf
  intro c
  apply tsub_le_iff_right.mpr
  have herror : Measurable (fun x => ‖f x - A.indicator (fun _ => (1 : ℝ)) x‖ₑ) :=
    (hf.sub (measurable_const.indicator hA)).enorm
  rw [← lintegral_add_right _ herror]
  refine (measure_le_indicator_deviation μ hA hhalf c).trans (lintegral_mono ?_)
  intro x
  let a : ℝ := A.indicator (fun _ => (1 : ℝ)) x
  change ‖a - c‖ₑ ≤ ‖f x - c‖ₑ + ‖f x - a‖ₑ
  have heq : (f x - c) + (a - f x) = a - c := by ring
  simpa only [heq, enorm_sub_rev (a : ℝ) (f x)] using
    (enorm_add_le (f x - c) (a - f x))

/-- A centered L¹ bound on compact Lipschitz functions gives the same bound
for all admissible relaxed-perimeter competitors. -/
theorem mul_measure_le_perimeter_of_centeredL1Mass
    (μ : Measure X) [IsFiniteMeasure μ] (h : ℝ≥0∞) (hfin : h ≠ ⊤)
    (hTest : ∀ f : CompactLipschitzL1 μ,
      h * centeredL1Mass μ f.val ≤ compactLipschitzVariation μ f)
    {A : Set X} (hA : MeasurableSet A) (hhalf : μ A ≤ μ univ / 2) :
    h * μ A ≤ perimeter μ A hA (measure_ne_top μ A) := by
  unfold perimeter totalVariation
  refine le_iInf fun seq => le_iInf fun hseq => ?_
  let I : X → ℝ := A.indicator (fun _ => 1)
  let err (n : ℕ) := ∫⁻ x, ‖(seq n).val x - I x‖ₑ ∂μ
  have hI : MemLp I 1 μ := (memLp_const (1 : ℝ)).indicator hA
  have htarget : hI.toLp I = indicatorConstLp 1 hA (measure_ne_top μ A) 1 := by
    apply Lp.ext
    exact hI.coeFn_toLp.trans indicatorConstLp_coeFn.symm
  rw [← htarget] at hseq
  have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (seq n).val)
    (fun n => (seq n).property.2.2) I hI).mp hseq
  have herr : Tendsto err atTop (𝓝 0) := by
    have hm n : AEStronglyMeasurable ((seq n).val - I) μ :=
      (seq n).property.2.2.aestronglyMeasurable.sub hI.aestronglyMeasurable
    simp_rw [eLpNorm_one_eq_lintegral_enorm (hm _), Pi.sub_apply] at hnorm
    exact hnorm
  have hlim : Tendsto (fun n => h * (μ A - err n)) atTop (𝓝 (h * μ A)) := by
    have hsub := ((ENNReal.continuous_sub_left (measure_ne_top μ A)).tendsto 0).comp herr
    change Tendsto ((h * ·) ∘ (μ A - ·) ∘ err) atTop (𝓝 _)
    simpa only [tsub_zero] using
      ((ENNReal.continuous_const_mul hfin).tendsto (μ A - 0)).comp hsub
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨K, hLip⟩ := (seq n).property.2.1
  exact (mul_le_mul_of_nonneg_left (measure_sub_indicator_error_le_centeredL1Mass
    μ hA hhalf hLip.continuous.measurable) (show 0 ≤ h from bot_le)).trans (hTest (seq n))

/-- The original relaxed Cheeger constant retains the full coefficient of
its centered L¹ slope bound. -/
theorem le_cheeger_of_centeredL1Mass
    (μ : Measure X) [IsFiniteMeasure μ] (h : ℝ≥0∞) (hfin : h ≠ ⊤)
    (hTest : ∀ f : CompactLipschitzL1 μ,
      h * centeredL1Mass μ f.val ≤ compactLipschitzVariation μ f) :
    h ≤ cheeger μ := by
  unfold cheeger
  refine le_iInf fun A => ?_
  exact (ENNReal.le_div_iff_mul_le (Or.inl A.property.choose_spec.1.ne')
    (Or.inl (measure_ne_top μ A.val))).mpr
    (mul_measure_le_perimeter_of_centeredL1Mass μ h hfin hTest A.property.choose
      A.property.choose_spec.2.1)

omit [MetricSpace X] [BorelSpace X] in
/-- Centered mass changes by at most the L¹ difference of the tests. -/
theorem centeredL1Mass_sub_error_le (μ : Measure X) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    centeredL1Mass μ f - (∫⁻ x, ‖f x - g x‖ₑ ∂μ) ≤ centeredL1Mass μ g := by
  apply le_iInf
  intro c
  apply tsub_le_iff_right.mpr
  have herror : Measurable (fun x => ‖f x - g x‖ₑ) := (hf.sub hg).enorm
  rw [← lintegral_add_right _ herror]
  refine (iInf_le (fun a : ℝ => ∫⁻ x, ‖f x - a‖ₑ ∂μ) c).trans (lintegral_mono ?_)
  intro x
  calc
    ‖f x - c‖ₑ = ‖(f x - g x) + (g x - c)‖ₑ := by rw [sub_add_sub_cancel]
    _ ≤ ‖f x - g x‖ₑ + ‖g x - c‖ₑ := enorm_add_le _ _
    _ = _ := add_comm _ _

end WP.Analysis.RelaxedCheeger
