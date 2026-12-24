import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SimpleFunc

noncomputable section
namespace WP.Probability
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

variable {E : Type*} [MeasurableSpace E]

/-- Nonnegative finite-range approximations that preserve the zero set. -/
def nonnegativeSimpleApprox (h : E → ℝ) (n : ℕ) : SimpleFunc E ℝ :=
  (SimpleFunc.eapprox (fun x => ENNReal.ofReal (h x)) n).map ENNReal.toReal

lemma nonnegativeSimpleApprox_nonneg (h : E → ℝ) (n : ℕ) (x : E) :
    0 ≤ nonnegativeSimpleApprox h n x := ENNReal.toReal_nonneg

lemma nonnegativeSimpleApprox_le (h : E → ℝ) (hh : Measurable h)
    (hn : ∀ x, 0 ≤ h x) (n : ℕ) (x : E) :
    nonnegativeSimpleApprox h n x ≤ h x := by
  have he : SimpleFunc.eapprox (fun x => ENNReal.ofReal (h x)) n x ≤ ENNReal.ofReal (h x) := by
    rw [← SimpleFunc.iSup_eapprox_apply hh.ennreal_ofReal x]
    exact le_iSup (fun n => SimpleFunc.eapprox (fun x => ENNReal.ofReal (h x)) n x) n
  have ht := ENNReal.toReal_mono (by simp : ENNReal.ofReal (h x) ≠ ∞) he
  simpa only [nonnegativeSimpleApprox, SimpleFunc.map_apply, ENNReal.toReal_ofReal (hn x)] using ht

lemma nonnegativeSimpleApprox_support (h : E → ℝ) (hh : Measurable h)
    (hn : ∀ x, 0 ≤ h x) (n : ℕ) :
    Function.support (nonnegativeSimpleApprox h n) ⊆ Function.support h := by
  intro x hx hzero
  apply hx
  apply le_antisymm _ (nonnegativeSimpleApprox_nonneg h n x)
  simpa only [hzero] using nonnegativeSimpleApprox_le h hh hn n x

lemma nonnegativeSimpleApprox_tendsto (h : E → ℝ) (hh : Measurable h)
    (hn : ∀ x, 0 ≤ h x) (x : E) :
    Tendsto (fun n => nonnegativeSimpleApprox h n x) atTop (𝓝 (h x)) := by
  have ht := (ENNReal.tendsto_toReal (by simp : ENNReal.ofReal (h x) ≠ ∞)).comp
    (SimpleFunc.tendsto_eapprox hh.ennreal_ofReal x)
  simpa only [Function.comp_def, nonnegativeSimpleApprox, SimpleFunc.map_apply,
    ENNReal.toReal_ofReal (hn x)] using ht

variable [TopologicalSpace E]

lemma integrable_nonneg_bounded_compact_support (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (h : E → ℝ) (hh : Measurable h) (hn : ∀ x, 0 ≤ h x)
    {C : ℝ} (hb : ∀ x, h x ≤ C) {K : Set E} (hK : IsCompact K)
    (hs : Function.support h ⊆ K) : Integrable h μ := by
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  apply Measure.integrableOn_of_bounded hK.measure_lt_top.ne hh.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn x)] using hb x

lemma nonnegativeSimpleApprox_integral_tendsto
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (h : E → ℝ) (hh : Measurable h) (hn : ∀ x, 0 ≤ h x)
    {C : ℝ} (hb : ∀ x, h x ≤ C) {K : Set E} (hK : IsCompact K)
    (hs : Function.support h ⊆ K) :
    Tendsto (fun n => ∫ x, nonnegativeSimpleApprox h n x ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence h
  · intro n
    exact (nonnegativeSimpleApprox h n).measurable.aestronglyMeasurable
  · exact integrable_nonneg_bounded_compact_support μ h hh hn hb hK hs
  · intro n
    apply Eventually.of_forall
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nonnegativeSimpleApprox_nonneg h n x)] using
      nonnegativeSimpleApprox_le h hh hn n x
  · exact Eventually.of_forall (nonnegativeSimpleApprox_tendsto h hh hn)

lemma nonnegativeSimpleApprox_exp_integral_tendsto
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (h : E → ℝ) (hh : Measurable h) (hn : ∀ x, 0 ≤ h x)
    {C : ℝ} (hb : ∀ x, h x ≤ C) {K : Set E} (hK : IsCompact K)
    (hs : Function.support h ⊆ K) :
    Tendsto (fun n => ∫ x, 1 - Real.exp (-nonnegativeSimpleApprox h n x) ∂μ)
      atTop (𝓝 (∫ x, 1 - Real.exp (-h x) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence h
  · intro n
    exact ((nonnegativeSimpleApprox h n).measurable.neg.exp.const_sub 1).aestronglyMeasurable
  · exact integrable_nonneg_bounded_compact_support μ h hh hn hb hK hs
  · intro n
    apply Eventually.of_forall
    intro x
    have hpos : 0 ≤ 1 - Real.exp (-nonnegativeSimpleApprox h n x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nonnegativeSimpleApprox_nonneg h n x)))
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have ht := Real.add_one_le_exp (-nonnegativeSimpleApprox h n x)
    have ha := nonnegativeSimpleApprox_le h hh hn n x
    linarith
  · apply Eventually.of_forall
    intro x
    exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp
      (nonnegativeSimpleApprox_tendsto h hh hn x).neg)

variable [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

lemma pointMeasure_laplace_measurable {h : E → ℝ} (hh : Measurable h) :
    Measurable (fun ξ : PointMeasure E => Real.exp (-(∫ x, h x ∂ξ.toMeasure))) :=
  (pointMeasure_integral_measurable hh).neg.exp

lemma nonnegativeSimpleApprox_laplace_expectation_tendsto
    (Q : ProbabilityMeasure (PointMeasure E))
    (h : E → ℝ) (hh : Measurable h) (hn : ∀ x, 0 ≤ h x)
    {C : ℝ} (hb : ∀ x, h x ≤ C) {K : Set E} (hK : IsCompact K)
    (hs : Function.support h ⊆ K) :
    Tendsto (fun n => ∫ ξ : PointMeasure E,
        Real.exp (-(∫ x, nonnegativeSimpleApprox h n x ∂ξ.toMeasure)) ∂Q)
      atTop (𝓝 (∫ ξ : PointMeasure E, Real.exp (-(∫ x, h x ∂ξ.toMeasure)) ∂Q)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    exact (pointMeasure_laplace_measurable (nonnegativeSimpleApprox h n).measurable).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    apply Eventually.of_forall
    intro ξ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (integral_nonneg (nonnegativeSimpleApprox_nonneg h n)))
  · apply Eventually.of_forall
    intro ξ
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (nonnegativeSimpleApprox_integral_tendsto ξ.toMeasure h hh hn hb hK hs).neg

end WP.Probability
