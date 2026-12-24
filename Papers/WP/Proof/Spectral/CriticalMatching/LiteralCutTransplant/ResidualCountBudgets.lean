import Mathlib

/-! The probability and mean budgets in the residual exhaustion argument. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory
open scoped ENNReal Topology

universe u

private theorem one_le_abs_nat_diff (m n : ℕ) (h : m≠n) :
    1≤|(m:ℝ)-(n:ℝ)| := by
  have hz : (m:ℤ)-(n:ℤ)≠0 := sub_ne_zero.mpr (by exact_mod_cast h)
  exact_mod_cast Int.one_le_abs hz

/-- L¹ error of the actual integer counts controls the probability of any
count mismatch, even though their distributions can vary with genus. -/
theorem residual_count_mismatch_measure_le_l1 {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (N Z : Ω→ℕ) (hN : Measurable N) (hZ : Measurable Z) :
    μ {x | N x≠Z x}≤∫⁻ x,ENNReal.ofReal |(N x:ℝ)-(Z x:ℝ)| ∂μ := by
  let e (x : Ω) := ENNReal.ofReal |(N x:ℝ)-(Z x:ℝ)|
  have hc := measurable_of_countable (fun n : ℕ=>(n:ℝ))
  have he : Measurable e := ENNReal.measurable_ofReal.comp ((hc.comp hN).sub (hc.comp hZ)).abs
  have h := meas_ge_le_lintegral_div (μ:=μ) he.aemeasurable
    (by norm_num : (1:ℝ≥0∞)≠0) (by norm_num : (1:ℝ≥0∞)≠⊤)
  rw [div_one] at h
  apply (measure_mono ?_).trans h
  intro x hx
  change (1:ℝ≥0∞)≤e x
  simpa only [e,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (one_le_abs_nat_diff _ _ hx)

/-- Markov for a genuine nonzero nonnegative integer count. -/
theorem residual_nonzero_count_measure_le_mean {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω→ℕ) (hZ : Measurable Z) :
    μ {x | 0<Z x}≤∫⁻ x,(Z x:ℝ≥0∞) ∂μ := by
  have h := meas_ge_le_lintegral_div (μ:=μ)
    (((measurable_of_countable (fun z : ℕ=>(z:ℝ≥0∞))).comp hZ).aemeasurable)
    (by norm_num : (1:ℝ≥0∞)≠0) (by norm_num : (1:ℝ≥0∞)≠⊤)
  rw [div_one] at h
  apply (measure_mono ?_).trans h
  intro x hx
  change (1:ℝ≥0∞)≤(Z x:ℝ≥0∞)
  exact_mod_cast (show 1≤Z x from hx)

/-- Corollary 16.2's mean step. The cusp count is dominated by the actual
total count; actual L¹ matching, model UI, and exclusion in probability
give mean exclusion on the same sequence of WP laws. -/
theorem residual_count_mean_tendsto_zero_of_probability
    {Ω : ℕ→Type u} [∀ g,MeasurableSpace (Ω g)]
    (μ : (g : ℕ)→Measure (Ω g)) (N Z : (g : ℕ)→Ω g→ℕ)
    (C : (g : ℕ)→Ω g→ℝ≥0∞)
    (hN : ∀ᶠ g in atTop,Measurable (N g)) (hZ : ∀ᶠ g in atTop,Measurable (Z g))
    (hC : ∀ᶠ g in atTop,Measurable (C g))
    (hDom : ∀ᶠ g in atTop,∀ x,C g x≤(N g x:ℝ≥0∞))
    (hL1 : Tendsto (fun g=>∫⁻ x,ENNReal.ofReal |(N g x:ℝ)-(Z g x:ℝ)| ∂μ g) atTop (𝓝 0))
    (hTail : ∀ ε : ℝ,0<ε→∃ K : ℕ,∀ᶠ g in atTop,
      (∫⁻ x,if K<Z g x then (Z g x:ℝ≥0∞) else 0 ∂μ g)≤ENNReal.ofReal ε)
    (hBad : Tendsto (fun g=>μ g {x | C g x≠0}) atTop (𝓝 0)) :
    Tendsto (fun g=>∫⁻ x,C g x ∂μ g) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases hTop : ε=⊤
  · exact Eventually.of_forall (fun _=>hTop ▸ le_top)
  let d : ℝ := ε.toReal/3
  have hd : 0<d := div_pos (ENNReal.toReal_pos hε.ne' hTop) (by norm_num)
  have hd' : 0<ENNReal.ofReal d := ENNReal.ofReal_pos.mpr hd
  obtain ⟨K,hK⟩ := hTail d hd
  have hScaled : Tendsto (fun g=>(K:ℝ≥0∞)*μ g {x | C g x≠0}) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hBad (Or.inr (ENNReal.natCast_ne_top K))
  filter_upwards [hN,hZ,hC,hDom,hK,ENNReal.tendsto_nhds_zero.1 hL1 _ hd',
    ENNReal.tendsto_nhds_zero.1 hScaled _ hd'] with g hgN hgZ hgC hD hK hL hS
  let e (x : Ω g) := ENNReal.ofReal |(N g x:ℝ)-(Z g x:ℝ)|
  let z (x : Ω g) := if K<Z g x then (Z g x:ℝ≥0∞) else 0
  let E := {x : Ω g | C g x≠0}
  have hc := measurable_of_countable (fun n : ℕ=>(n:ℝ))
  have he : Measurable e := ENNReal.measurable_ofReal.comp ((hc.comp hgN).sub (hc.comp hgZ)).abs
  have hz : Measurable z := ((measurable_of_countable (fun n : ℕ=>(n:ℝ≥0∞))).comp hgZ).ite
    (measurableSet_lt measurable_const hgZ) measurable_const
  have hE : MeasurableSet E := (measurableSet_eq_fun hgC measurable_const).compl
  have hPoint (x : Ω g) : C g x≤e x+z x+E.indicator (fun _=>(K:ℝ≥0∞)) x := by
    by_cases hX : C g x=0
    · simp [hX]
    rw [indicator_of_mem (show x∈E from hX)]
    have hreal : (N g x:ℝ)≤|(N g x:ℝ)-(Z g x:ℝ)|+(Z g x:ℝ) := by
      linarith [le_abs_self ((N g x:ℝ)-(Z g x:ℝ))]
    have hDom : (N g x:ℝ≥0∞)≤e x+(Z g x:ℝ≥0∞) := by
      have hh := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at hh
      exact hh
    have hz' : (Z g x:ℝ≥0∞)≤z x+(K:ℝ≥0∞) := by
      by_cases hx : K<Z g x
      · simp [z,hx]
      · simpa only [z,ite_eq_right hx,zero_add] using Nat.cast_le.mpr (le_of_not_gt hx)
    rw [add_assoc]
    exact (hD x).trans (hDom.trans (add_le_add le_rfl hz'))
  calc
    _ ≤ ∫⁻ x,e x+z x+E.indicator (fun _=>(K:ℝ≥0∞)) x ∂μ g := lintegral_mono hPoint
    _ = (∫⁻ x,e x+z x ∂μ g)+(∫⁻ x,E.indicator (fun _=>(K:ℝ≥0∞)) x ∂μ g) :=
      lintegral_add_left (he.add hz) _
    _ = (∫⁻ x,e x ∂μ g)+(∫⁻ x,z x ∂μ g)+(K:ℝ≥0∞)*μ g E := by
      rw [lintegral_add_left he,lintegral_indicator hE,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal d+ENNReal.ofReal d+ENNReal.ofReal d := add_le_add (add_le_add hL hK) hS
    _ = ε := by
      rw [←ENNReal.ofReal_add hd.le hd.le,←ENNReal.ofReal_add (by positivity) hd.le,
        show d+d+d=ε.toReal by dsimp only [d];ring,ENNReal.ofReal_toReal hTop]

end WP.V5.Stage1.LiteralCutTransplant
