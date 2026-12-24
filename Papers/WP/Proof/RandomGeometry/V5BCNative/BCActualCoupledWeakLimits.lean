import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Changing an observation by an error that vanishes in probability
preserves its weak law, even when the original sample space varies. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace WP.V5.Brownian.BC

private theorem integral_test_difference_le {A E : Type*} [MeasurableSpace A] [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (p : ProbabilityMeasure A)
    (x y : A → E) (hx : Measurable x) (hy : Measurable y) (f : E → ℝ)
    (L : ℝ≥0) (hL : LipschitzWith L f) (M : ℝ)
    (hBound : ∀ a b, dist (f a) (f b) ≤ M) (η : ℝ) (hη : 0 < η) :
    |(∫ z, f z ∂(p.map y).toMeasure) - (∫ z, f z ∂(p.map x).toMeasure)| ≤
      (L : ℝ) * η + M * p.toMeasure.real {a | η ≤ dist (y a) (x a)} := by
  let μ := p.toMeasure
  let S : Set A := {a | η ≤ dist (y a) (x a)}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hy.dist hx)
  have hF : Measurable f := hL.continuous.measurable
  let z := x p.nonempty.some
  have hInt (v : A → E) (hv : Measurable v) : Integrable (fun a => f (v a)) μ := by
    refine Integrable.of_bound (hF.comp hv).aestronglyMeasurable (|f z| + M)
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs,add_comm,←sub_le_iff_le_add]
    exact (abs_sub_abs_le_abs_sub (f (v a)) (f z)).trans (hBound _ _)
  have hDiff : Integrable (fun a => f (y a)-f (x a)) μ := (hInt y hy).sub (hInt x hx)
  have hDom (a : A) : ‖f (y a)-f (x a)‖ ≤ (L : ℝ)*η + S.indicator (fun _ => M) a := by
    by_cases h : a ∈ S
    · rw [Set.indicator_of_mem h,←dist_eq_norm]
      exact (hBound _ _).trans (le_add_of_nonneg_left (by positivity))
    · have ha : dist (y a) (x a) ≤ η := le_of_lt (lt_of_not_ge h)
      rw [Set.indicator_of_notMem h,add_zero,←dist_eq_norm]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ha L.property)
  have hConst : Integrable (fun _ : A => (L : ℝ)*η) μ := integrable_const _
  have hIndicator : Integrable (S.indicator (fun _ => M)) μ :=
    (integrable_const M).indicator hS
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map hy.aemeasurable hF.aestronglyMeasurable,
    integral_map hx.aemeasurable hF.aestronglyMeasurable,←integral_sub (hInt y hy) (hInt x hx),
    ←Real.norm_eq_abs]
  calc
    _ ≤ ∫ a, ‖f (y a)-f (x a)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ a, (L : ℝ)*η + S.indicator (fun _ => M) a ∂μ :=
      integral_mono hDiff.norm (hConst.add hIndicator) hDom
    _ = (L : ℝ)*η + M*μ.real S := by
      rw [integral_add hConst hIndicator,integral_indicator hS,integral_const,integral_const]
      simp only [probReal_univ,one_mul,measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter,smul_eq_mul]
      ring

/-- A vanishing error on each original sample space transfers weak
convergence between its two measurable observations. -/
theorem tendsto_probabilityMeasure_map_of_dist_in_probability
    {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (p : ∀ n, ProbabilityMeasure (A n))
    (x y : ∀ n, A n → E) (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    (q : ProbabilityMeasure E) (hWeak : Tendsto (fun n => (p n).map (x n)) atTop (𝓝 q))
    (hErr : ∀ η > 0, Tendsto (fun n => (p n).toMeasure.real
      {a | η ≤ dist (y n a) (x n a)}) atTop (𝓝 0)) :
    Tendsto (fun n => (p n).map (y n)) atTop (𝓝 q) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hWeak ⊢
  intro f hBound hLip
  have hX := hWeak f hBound hLip
  obtain ⟨M,hM₀⟩ := hBound
  obtain ⟨L,hL⟩ := hLip
  let B := max 0 M
  have hB : ∀ a b, dist (f a) (f b) ≤ B := fun a b => (hM₀ a b).trans (le_max_right _ _)
  let bX (n : ℕ) := ∫ z, f z ∂((p n).map (x n)).toMeasure
  let bY (n : ℕ) := ∫ z, f z ∂((p n).map (y n)).toMeasure
  have hZero : Tendsto (fun n => bY n-bX n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (2*((L : ℝ)+1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hLη : (L : ℝ)*η < ε := by
      have hPos : 0 < 2*((L : ℝ)+1) := by positivity
      dsimp only [η]
      rw [←mul_div_assoc,div_lt_iff₀ hPos]
      nlinarith [L.property]
    have hBoundLimit : Tendsto (fun n => (L : ℝ)*η + B * (p n).toMeasure.real
        {a | η ≤ dist (y n a) (x n a)}) atTop (𝓝 ((L : ℝ)*η)) := by
      simpa only [mul_zero,add_zero] using ((hErr η hη).const_mul B).const_add ((L : ℝ)*η)
    filter_upwards [hBoundLimit.eventually_lt_const hLη] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (integral_test_difference_le (p n) (x n) (y n) (hx n) (hy n) f L hL B hB η hη).trans_lt hn
  have hY := hZero.add hX
  simpa only [sub_add_cancel,zero_add,bY,bX] using hY

end WP.V5.Brownian.BC
