import Papers.WP.Proof.Local.AngularCutStability
import Papers.WP.Proof.Local.AngularStationaryRecursion

/-! Uniform decay of the error from moving the truncation by one step. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory
open WP.V5.Brownian.SpineCut

theorem truncatedSecond_spine (S : SourceFamily) {e : ℝ} (he : 0 < e)
    (n : ℕ) (x : SpineType) :
    truncatedSecond S e n x =
      ∫ w, truncatedReward e n w.val ^ 2 ∂(S x).probability := by
  exact integral_map measurable_subtype_coe.aemeasurable
    ((measurable_truncatedReward he n).pow_const 2).aestronglyMeasurable

theorem spine_ae_earliest (x : SpineType) (T : ClassicalSpineSource x) :
    ∀ᵐ w ∂T.probability, ∃ k, w.val ∈ earliestCutEvent k := by
  have h := ae_of_ae_map measurable_subtype_coe.aemeasurable (source_ae_earliestCutEvent x T)
  exact h.mono fun w hw => mem_iUnion.mp hw

theorem truncation_difference_small (S : SourceFamily) {e : ℝ} (he : 0 < e)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ∀ ω, |truncatedReward e n ω| ≤ (n+1 : ℝ)*C)
    (n : ℕ) (x : SpineType) :
    |truncatedSecond S e (n+1) x - truncatedSecond S e n x| ≤
      (S x).probability.real {w | (n : ℕ∞) ≤ firstAngularCut x w} * (2 * (((n : ℝ)+2)*C)^2) := by
  have := (S x).isProbability
  let E : Set (Spine x.val) := {w | (n : ℕ∞) ≤ firstAngularCut x w}
  let : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_firstAngularCut x)
  let B := 2 * (((n : ℝ)+2)*C)^2
  have hi (j : ℕ) : Integrable (fun w => truncatedReward e j w.val ^ 2) (S x).probability :=
    (integrable_map_measure ((measurable_truncatedReward he j).pow_const 2).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp (truncatedReward_integrable he j (sourceKernel S x)).2
  rw [truncatedSecond_spine S he,truncatedSecond_spine S he, ← integral_sub (hi (n+1)) (hi n),
    ← Real.norm_eq_abs]
  have hj : Integrable (E.indicator (fun _ => B)) (S x).probability :=
    (integrable_const B).indicator hE
  refine (norm_integral_le_of_norm_le hj ?_).trans_eq ?_
  · filter_upwards [spine_ae_earliest x (S x)] with w hw
    by_cases h : w ∈ E
    · rw [indicator_of_mem h,Real.norm_eq_abs]
      have h₁ : |truncatedReward e (n+1) w.val| ≤ ((n : ℝ)+2)*C := by
        refine (hb _ _).trans_eq ?_
        push_cast
        ring
      have h₂ : |truncatedReward e n w.val| ≤ ((n : ℝ)+2)*C :=
        (hb _ _).trans (mul_le_mul_of_nonneg_right (by linarith) hC)
      refine (abs_sub _ _).trans ?_
      rw [abs_pow,abs_pow]
      exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
        (pow_le_pow_left₀ (abs_nonneg _) h₂ 2)).trans_eq (two_mul _).symm
    · obtain ⟨k,hk⟩ := hw
      have hv (i : ℕ) : ∃ θ, ValidStep θ (w.val i) := ⟨_,w.property i⟩
      have hl : k < n := by
        have hh : (k : ℕ∞) < n := (firstAngularCut_lower (x := x) (w := w) hk).trans_lt
          (lt_of_not_ge h)
        exact_mod_cast hh
      rw [indicator_of_notMem h,truncatedReward_stable e k (n+1) w.val hv hk (by omega),
        truncatedReward_stable e k n w.val hv hk hl,sub_self,norm_zero]
  · rw [integral_indicator_const B hE,smul_eq_mul]

end WP.V5.Brownian.BC.StationaryLabelPair
